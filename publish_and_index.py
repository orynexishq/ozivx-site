#!/usr/bin/env python3
"""Publish an OZIVX review to Dev.to and submit its URLs to IndexNow.

Usage:
    python publish_and_index.py <slug>
    python publish_and_index.py --indexnow-only <slug>
    python publish_and_index.py bytechef --dry-run
"""

from __future__ import annotations

import argparse
import html
import json
import os
import re
import sys
import urllib.error
import urllib.request
from html.parser import HTMLParser
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SITE_HOST = "ozivx.com"
SITE_ORIGIN = f"https://{SITE_HOST}"
DEVTO_API_URL = "https://dev.to/api/articles"
INDEXNOW_API_URL = "https://api.indexnow.org/indexnow"
USER_AGENT = "ozivx-publish-and-index/1.0 (+https://ozivx.com)"


def load_env_file(env_path: Path) -> Dict[str, str]:
    """Load key=value pairs from .env using python-dotenv if available, else stdlib."""
    values: Dict[str, str] = {}
    if not env_path.is_file():
        return values

    try:
        from dotenv import dotenv_values  # type: ignore

        raw = dotenv_values(env_path)
        for k, v in raw.items():
            if k and v is not None:
                values[k] = v
        return values
    except ImportError:
        pass

    for raw_line in env_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("export "):
            line = line[len("export ") :].strip()
        if "=" not in line:
            continue
        key, val = line.split("=", 1)
        key = key.strip()
        val = val.strip()
        if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
            val = val[1:-1]
        if key:
            values[key] = val
    return values


def get_devto_api_key(repo_root: Path) -> str:
    """Retrieve DEVTO_API_KEY from .env (preferred) or process environment."""
    env_values = load_env_file(repo_root / ".env")
    api_key = (env_values.get("DEVTO_API_KEY") or os.environ.get("DEVTO_API_KEY") or "").strip()
    if not api_key:
        raise RuntimeError(
            "DEVTO_API_KEY not found. Add DEVTO_API_KEY=... to your .env file "
            f"in {repo_root} or set it in your environment."
        )
    return api_key


def find_indexnow_key(repo_root: Path) -> Tuple[str, str]:
    """Locate the IndexNow verification .txt file in the repository root.

    Returns (key, key_location_url).
    """
    hex_key_re = re.compile(r"^[0-9a-fA-F]{8,128}$")
    for txt_file in sorted(repo_root.glob("*.txt")):
        if txt_file.name.lower() == "robots.txt":
            continue
        stem = txt_file.stem.strip()
        content = txt_file.read_text(encoding="utf-8").strip()
        if stem == content and hex_key_re.match(content):
            return content, f"{SITE_ORIGIN}/{txt_file.name}"

    raise RuntimeError(
        f"No IndexNow verification key file (*.txt matching its own filename) found in {repo_root}."
    )


def resolve_outbound_url(repo_root: Path, slug: str, raw_html: str) -> str:
    """Resolve the best outbound URL for a review slug."""
    affiliate_path = repo_root / "affiliate-links.json"
    if affiliate_path.is_file():
        try:
            data = json.loads(affiliate_path.read_text(encoding="utf-8"))
            entry = (data.get("links") or {}).get(slug) or {}
            resolved = (entry.get("affiliate_url") or entry.get("fallback_url") or "").strip()
            if resolved:
                return resolved
        except (json.JSONDecodeError, OSError):
            pass

    manifest_path = repo_root / "reviews-manifest.json"
    if manifest_path.is_file():
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            for item in manifest.get("reviews") or []:
                if item.get("slug") == slug and item.get("website"):
                    return str(item["website"]).strip()
        except (json.JSONDecodeError, OSError):
            pass

    m = re.search(r'var\s+fallbackUrl\s*=\s*["\']([^"\']+)["\']', raw_html)
    if m:
        return m.group(1).strip()

    return f"{SITE_ORIGIN}/reviews/{slug}/"


def derive_devto_tags(category: str, slug: str, repo_root: Path) -> List[str]:
    """Generate up to 4 valid Dev.to tags (lowercase alphanumeric only)."""
    cat_key = ""
    manifest_path = repo_root / "reviews-manifest.json"
    if manifest_path.is_file():
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            for item in manifest.get("reviews") or []:
                if item.get("slug") == slug:
                    cat_key = str(item.get("cat_key") or "").lower().strip()
                    if not category and item.get("category"):
                        category = str(item["category"]).strip()
                    break
        except (json.JSONDecodeError, OSError):
            pass

    cat_lower = category.lower()
    if cat_key == "automation" or "automation" in cat_lower or "workflow" in cat_lower:
        raw_tags = ["ai", "automation", "saas", "productivity"]
    elif cat_key == "coding" or "coding" in cat_lower or "dev" in cat_lower:
        raw_tags = ["ai", "devtools", "programming", "saas"]
    elif cat_key == "content" or "video" in cat_lower or "content" in cat_lower:
        raw_tags = ["ai", "video", "saas", "productivity"]
    else:
        raw_tags = ["ai", "saas", "software", "productivity"]

    clean_tags: List[str] = []
    for tag in raw_tags:
        cleaned = re.sub(r"[^a-z0-9]", "", tag.lower())
        if cleaned and cleaned not in clean_tags:
            clean_tags.append(cleaned)
        if len(clean_tags) == 4:
            break
    return clean_tags


class _ReviewMainToMarkdown(HTMLParser):
    """Convert the <main class="card"> HTML fragment into clean Markdown."""

    def __init__(self, resolved_outbound_url: str) -> None:
        super().__init__(convert_charrefs=True)
        self.resolved_outbound_url = resolved_outbound_url
        self.chunks: List[str] = []
        self._skip_depth = 0
        self._in_link = False
        self._link_href = ""
        self._link_text: List[str] = []
        self._list_stack: List[Tuple[str, int]] = []
        self._in_li = False
        self._li_buf: List[str] = []
        self._in_table = False
        self._table_rows: List[List[str]] = []
        self._current_row: List[str] = []
        self._in_cell = False
        self._cell_buf: List[str] = []
        self._in_blockquote = False

    def _emit(self, text: str) -> None:
        if self._skip_depth > 0:
            return
        if self._in_link:
            self._link_text.append(text)
        elif self._in_cell:
            self._cell_buf.append(text)
        elif self._in_li:
            self._li_buf.append(text)
        else:
            self.chunks.append(text)

    def _clean_href(self, href: str) -> str:
        href = href.strip()
        if "{{AFFILIATE_LINK_" in href:
            return self.resolved_outbound_url
        if href.startswith("/"):
            return f"{SITE_ORIGIN}{href}"
        return href

    def handle_starttag(self, tag: str, attrs: List[Tuple[str, Optional[str]]]) -> None:
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        tag = tag.lower()

        if self._skip_depth > 0:
            self._skip_depth += 1
            return

        if tag == "div" and "bottom-cta" in attr_map.get("class", "").split():
            self._skip_depth = 1
            return

        if tag in ("script", "style"):
            self._skip_depth = 1
            return

        if tag == "h2":
            self._emit("\n\n## ")
        elif tag == "h3":
            self._emit("\n\n### ")
        elif tag == "h4":
            self._emit("\n\n#### ")
        elif tag == "p":
            if self._in_blockquote:
                self._emit("\n> ")
            else:
                self._emit("\n\n")
        elif tag == "br":
            self._emit("\n")
        elif tag in ("strong", "b"):
            self._emit("**")
        elif tag in ("em", "i"):
            self._emit("*")
        elif tag == "code":
            self._emit("`")
        elif tag == "blockquote":
            self._in_blockquote = True
            self._emit("\n\n> ")
        elif tag == "ul":
            self._list_stack.append(("ul", 0))
            self._emit("\n")
        elif tag == "ol":
            self._list_stack.append(("ol", 0))
            self._emit("\n")
        elif tag == "li":
            if self._list_stack:
                kind, count = self._list_stack[-1]
                self._list_stack[-1] = (kind, count + 1)
            self._in_li = True
            self._li_buf = []
        elif tag == "a":
            self._in_link = True
            self._link_href = self._clean_href(attr_map.get("href", ""))
            self._link_text = []
        elif tag == "table":
            self._in_table = True
            self._table_rows = []
        elif tag == "tr" and self._in_table:
            self._current_row = []
        elif tag in ("th", "td") and self._in_table:
            self._in_cell = True
            self._cell_buf = []

    def handle_endtag(self, tag: str) -> None:
        tag = tag.lower()

        if self._skip_depth > 0:
            self._skip_depth -= 1
            return

        if tag in ("h2", "h3", "h4"):
            self._emit("\n")
        elif tag in ("strong", "b"):
            self._emit("**")
        elif tag in ("em", "i"):
            self._emit("*")
        elif tag == "code":
            self._emit("`")
        elif tag == "blockquote":
            self._in_blockquote = False
            self._emit("\n")
        elif tag in ("ul", "ol"):
            if self._list_stack:
                self._list_stack.pop()
            self._emit("\n")
        elif tag == "li":
            item_text = "".join(self._li_buf).strip()
            # Clean up any redundant leading bullet characters embedded in HTML source
            item_text = re.sub(r"^[-•]\s+", "", item_text)
            self._in_li = False
            self._li_buf = []
            if self._list_stack and self._list_stack[-1][0] == "ol":
                prefix = f"{self._list_stack[-1][1]}. "
            else:
                prefix = "- "
            self._emit(f"\n{prefix}{item_text}")
        elif tag == "a":
            label = "".join(self._link_text).strip()
            href = self._link_href
            self._in_link = False
            self._link_href = ""
            self._link_text = []
            md_link = f"[{label}]({href})" if href else label
            self._emit(md_link)
        elif tag in ("th", "td") and self._in_table:
            cell = " ".join("".join(self._cell_buf).split()).replace("|", r"\|")
            self._current_row.append(cell)
            self._in_cell = False
            self._cell_buf = []
        elif tag == "tr" and self._in_table:
            if self._current_row:
                self._table_rows.append(self._current_row)
            self._current_row = []
        elif tag == "table" and self._in_table:
            self._in_table = False
            if self._table_rows:
                header = self._table_rows[0]
                lines = [
                    "| " + " | ".join(header) + " |",
                    "| " + " | ".join("---" for _ in header) + " |",
                ]
                for row in self._table_rows[1:]:
                    padded = row + [""] * max(0, len(header) - len(row))
                    lines.append("| " + " | ".join(padded[: len(header)]) + " |")
                self._emit("\n\n" + "\n".join(lines) + "\n")
            self._table_rows = []

    def handle_data(self, data: str) -> None:
        if self._skip_depth > 0:
            return
        if not data:
            return
        # Collapse whitespace runs while preserving meaningful spaces
        collapsed = re.sub(r"\s+", " ", data)
        if collapsed == " " and not (self._in_link or self._in_cell or self._in_li):
            if self.chunks and self.chunks[-1].endswith(("\n", " ")):
                return
        self._emit(collapsed)

    def get_markdown(self) -> str:
        raw = "".join(self.chunks)
        raw = re.sub(r"[ \t]+\n", "\n", raw)
        raw = re.sub(r"\n{3,}", "\n\n", raw)
        return raw.strip()


def extract_review_data(repo_root: Path, slug: str) -> Dict[str, object]:
    """Read reviews/<slug>/index.html and extract Dev.to article fields."""
    html_path = repo_root / "reviews" / slug / "index.html"
    if not html_path.is_file():
        raise FileNotFoundError(f"Review HTML not found: {html_path}")

    raw_html = html_path.read_text(encoding="utf-8")
    canonical_url = f"{SITE_ORIGIN}/reviews/{slug}/"

    # Title: prefer <h1> inside hero-card, fallback to <title>
    h1_match = re.search(r"<h1[^>]*>(.*?)</h1>", raw_html, flags=re.IGNORECASE | re.DOTALL)
    title_match = re.search(r"<title[^>]*>(.*?)</title>", raw_html, flags=re.IGNORECASE | re.DOTALL)
    raw_title = h1_match.group(1) if h1_match else (title_match.group(1) if title_match else slug)
    title = html.unescape(re.sub(r"<[^>]+>", "", raw_title)).strip()

    # Meta description
    desc_match = re.search(
        r'<meta\s+name=["\']description["\']\s+content=["\'](.*?)["\']',
        raw_html,
        flags=re.IGNORECASE | re.DOTALL,
    )
    description = html.unescape(desc_match.group(1)).strip() if desc_match else ""

    # Hero metadata badges & quick facts
    category = ""
    score = ""
    badges = re.findall(
        r'<span\s+class=["\']([^"\']*\bbadge\b[^"\']*)["\'][^>]*>(.*?)</span>',
        raw_html,
        flags=re.IGNORECASE | re.DOTALL,
    )
    for cls, val in badges:
        text = html.unescape(re.sub(r"<[^>]+>", "", val)).strip()
        if "badge-score" in cls:
            score = text
        elif not category:
            category = text

    meta_boxes = re.findall(
        r'<div\s+class=["\']meta-box["\'][^>]*>\s*<span>(.*?)</span>\s*<strong>(.*?)</strong>\s*</div>',
        raw_html,
        flags=re.IGNORECASE | re.DOTALL,
    )

    # Extract <main class="card">...</main>
    main_match = re.search(r"<main[^>]*>(.*?)</main>", raw_html, flags=re.IGNORECASE | re.DOTALL)
    if not main_match:
        raise ValueError(f"Could not find <main> content block in {html_path}")

    resolved_url = resolve_outbound_url(repo_root, slug, raw_html)
    converter = _ReviewMainToMarkdown(resolved_outbound_url=resolved_url)
    converter.feed(main_match.group(1))
    converter.close()
    main_md = converter.get_markdown()

    # Build clean intro snapshot from hero metadata
    intro_lines: List[str] = []
    if category or score:
        header_parts = [p for p in (category, score) if p]
        intro_lines.append(f"**{' | '.join(header_parts)}**")
    if meta_boxes:
        for label_raw, value_raw in meta_boxes:
            label = html.unescape(re.sub(r"<[^>]+>", "", label_raw)).strip()
            value = html.unescape(re.sub(r"<[^>]+>", "", value_raw)).strip()
            if label and value:
                intro_lines.append(f"- **{label}:** {value}")

    sections: List[str] = []
    if intro_lines:
        sections.append("\n".join(intro_lines))
    sections.append(main_md)
    sections.append(
        "---\n\n"
        f"*Originally published on [OZIVX]({canonical_url}). "
        "Disclosure: Some outbound links may be affiliate links; if you purchase through them, "
        "OZIVX may earn a commission at no extra cost to you.*"
    )

    body_markdown = "\n\n".join(sections).strip()
    tags = derive_devto_tags(category, slug, repo_root)

    return {
        "title": title,
        "description": description,
        "tags": tags,
        "canonical_url": canonical_url,
        "body_markdown": body_markdown,
    }


def publish_to_devto(article_data: Dict[str, object], api_key: str) -> Dict[str, object]:
    """POST the article to Dev.to API with published=true and canonical_url set."""
    payload = {
        "article": {
            "title": article_data["title"],
            "published": True,
            "body_markdown": article_data["body_markdown"],
            "tags": article_data["tags"],
            "description": article_data["description"],
            "canonical_url": article_data["canonical_url"],
        }
    }
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        DEVTO_API_URL,
        data=body,
        method="POST",
        headers={
            "Content-Type": "application/json",
            "Accept": "application/vnd.forem.api-v1+json",
            "api-key": api_key,
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            resp_body = resp.read().decode("utf-8")
            return json.loads(resp_body) if resp_body else {"status": resp.status}
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"Dev.to API returned HTTP {exc.code}: {err_body}") from exc


def submit_to_indexnow(slug: str, key: str, key_location: str) -> Tuple[int, str]:
    """Submit the review URL and sitemap.xml to the IndexNow API."""
    payload = {
        "host": SITE_HOST,
        "key": key,
        "keyLocation": key_location,
        "urlList": [
            f"{SITE_ORIGIN}/reviews/{slug}/",
            f"{SITE_ORIGIN}/sitemap.xml",
        ],
    }
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        INDEXNOW_API_URL,
        data=body,
        method="POST",
        headers={
            "Content-Type": "application/json; charset=utf-8",
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            return resp.status, resp.read().decode("utf-8", errors="replace").strip()
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"IndexNow API returned HTTP {exc.code}: {err_body}") from exc


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Publish an OZIVX review to Dev.to and submit URLs to IndexNow."
    )
    parser.add_argument("slug", help="Review slug under reviews/<slug>/index.html (e.g. bytechef)")
    parser.add_argument(
        "--indexnow-only",
        action="store_true",
        help="Skip Dev.to publishing and submit the review URL and sitemap.xml directly to IndexNow.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Parse and print the Dev.to and IndexNow payloads without making network requests.",
    )
    args = parser.parse_args(argv)

    slug = args.slug.strip().strip("/")
    repo_root = Path(__file__).resolve().parent

    html_path = repo_root / "reviews" / slug / "index.html"
    if not html_path.is_file():
        raise FileNotFoundError(f"Review HTML not found: {html_path}")

    indexnow_key, indexnow_key_location = find_indexnow_key(repo_root)

    if args.indexnow_only:
        if args.dry_run:
            print("=== DRY RUN (IndexNow only, no network requests sent) ===")
            print(f"IndexNow Key:  {indexnow_key} ({indexnow_key_location})")
            print(
                "IndexNow URLs: "
                f"{SITE_ORIGIN}/reviews/{slug}/, {SITE_ORIGIN}/sitemap.xml"
            )
            return 0

        print(f"[1/1] Submitting {SITE_ORIGIN}/reviews/{slug}/ and sitemap.xml to IndexNow...")
        status, msg = submit_to_indexnow(slug, indexnow_key, indexnow_key_location)
        detail = f" ({msg})" if msg else ""
        print(f"      IndexNow response: HTTP {status}{detail}")
        return 0

    article = extract_review_data(repo_root, slug)

    if args.dry_run:
        print("=== DRY RUN (no network requests sent) ===")
        print(f"Title:         {article['title']}")
        print(f"Description:   {article['description']}")
        print(f"Tags:          {article['tags']}")
        print(f"Canonical URL: {article['canonical_url']}")
        print(f"IndexNow Key:  {indexnow_key} ({indexnow_key_location})")
        print(
            "IndexNow URLs: "
            f"{SITE_ORIGIN}/reviews/{slug}/, {SITE_ORIGIN}/sitemap.xml"
        )
        print("\n--- Body Markdown Preview ---\n")
        print(article["body_markdown"])
        return 0

    api_key = get_devto_api_key(repo_root)

    print(f"[1/2] Publishing '{article['title']}' to Dev.to...")
    devto_resp = publish_to_devto(article, api_key)
    print(f"      Published on Dev.to: {devto_resp.get('url', devto_resp)}")

    print(f"[2/2] Submitting {SITE_ORIGIN}/reviews/{slug}/ and sitemap.xml to IndexNow...")
    status, msg = submit_to_indexnow(slug, indexnow_key, indexnow_key_location)
    detail = f" ({msg})" if msg else ""
    print(f"      IndexNow response: HTTP {status}{detail}")

    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"Error: {exc}", file=sys.stderr)
        raise SystemExit(1)
