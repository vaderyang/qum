#!/usr/bin/env python3
"""Check repository-relative Markdown links and fragments offline."""
import html
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
CODE_SPAN = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)")
HEADING = re.compile(r"^ {0,3}#{1,6}(?:[ \t]+|$)(.*)$")
SETEXT = re.compile(r"^ {0,3}(?:=+|-+)[ \t]*$")
LABEL = r"(?<!\\)\[(?:[^\[\]\\]|\\.|\[[^\[\]]*\])*\]"
DESTINATION = r"<([^<>\n]*)>|((?:\\.|[^\s()<>\\]|\([^()\s]*\))+)"
TITLE = r'''(?:\s+(?:"[^"]*"|'[^']*'|\([^()]*\)))?'''
INLINE = re.compile(LABEL + r"\(\s*(?:" + DESTINATION + r")" + TITLE + r"\s*\)")
REFERENCE = re.compile(r"^ {0,3}" + LABEL + r":\s*(?:" + DESTINATION + r")")
HTML_ANCHOR = re.compile(r"<a\b[^>]*\b(?:id|name)\s*=\s*['\"]([^'\"]+)['\"]", re.I)
LINE_ANCHOR = re.compile(r"L([1-9]\d*)(?:-L?([1-9]\d*))?")


def markdown_lines(path):
    fence = None
    for line in path.read_text(encoding="utf-8").splitlines():
        marker = FENCE.fullmatch(line)
        if fence:
            if marker and marker[1].startswith(fence) and not marker[2].strip():
                fence = None
            yield ""
        elif marker:
            fence = marker[1]
            yield ""
        elif line.startswith(("    ", "\t")):
            yield ""
        else:
            yield line


def heading_slug(heading):
    heading = CODE_SPAN.sub(r"\2", heading)
    heading = re.sub(LABEL + r"\([^)]+\)", lambda m: m[0][1:m[0].rfind("]")], heading)
    heading = re.sub(r"<[^>]+>", "", heading)
    heading = re.sub(r"(?<!\w)(_+)(\S(?:.*?\S)?)\1(?!\w)", r"\2", heading)
    return "".join(char for char in html.unescape(heading).strip().lower().replace(" ", "-")
                   if char.isalnum() or char in "-_")


def anchors(lines):
    # GitHub preserves hyphens, including those from repeated
    # spaces, and suffix duplicate headings with -1, -2 and so on.
    explicit = set()
    headings = set()
    for index, line in enumerate(lines):
        explicit.update(HTML_ANCHOR.findall(CODE_SPAN.sub("", line)))
        match = HEADING.fullmatch(line)
        if match:
            heading = re.sub(r"[ \t]+#+[ \t]*$", "", match[1])
        elif index and SETEXT.fullmatch(line) and lines[index - 1].strip():
            heading = lines[index - 1]
        else:
            continue
        base = heading_slug(heading)
        slug = base
        suffix = 1
        while slug in headings:
            slug = f"{base}-{suffix}"
            suffix += 1
        headings.add(slug)
    return headings | explicit


def destinations(line):
    # Backticks in link labels are common, but links shown as code are inert.
    prose = CODE_SPAN.sub(lambda match: " " * len(match[0]), line)
    definition = REFERENCE.match(prose)
    for link in [definition] if definition else INLINE.finditer(prose):
        yield link[1] if link[1] is not None else link[2]


def repository_files(root):
    if (root / ".git").exists():
        raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
        paths = {Path(os.fsdecode(name)) for name in raw.split(b"\0") if name}
        return {path for path in paths if (root / path).is_file()}
    # Source archives omit Git metadata.
    files = set()
    for directory, dirs, names in os.walk(root):
        dirs[:] = [name for name in dirs if name not in {".git", ".lake", "target"}]
        files.update((Path(directory) / name).relative_to(root) for name in names)
    return files


def main():
    root = Path.cwd()
    files = repository_files(root)
    directories = {parent for path in files for parent in path.parents}
    documents = {path: list(markdown_lines(path))
                 for path in files if path.suffix.lower() == ".md"}
    fragments = {path: anchors(lines) for path, lines in documents.items()}
    errors = []
    checked = 0
    source_lengths = {}
    for source, lines in sorted(documents.items()):
        for number, line in enumerate(lines, 1):
            for destination in destinations(line):
                url = urlsplit(html.unescape(destination))
                if url.scheme or url.netloc:
                    continue
                checked += 1
                path = unquote(url.path)
                relative = source.parent / path if path else source
                if path.startswith("/"):
                    relative = Path(path.lstrip("/"))
                target = Path(os.path.normpath(relative))
                location = f"{source}:{number}: {destination}"
                if target not in files and target not in directories:
                    errors.append(f"{location}: missing path {target}")
                    continue
                fragment = unquote(url.fragment)
                if not fragment or fragment in fragments.get(target, ()):
                    continue
                match = LINE_ANCHOR.fullmatch(fragment)
                if match and target in files:
                    if target not in source_lengths:
                        source_lengths[target] = len(target.read_bytes().splitlines())
                    first = int(match[1])
                    last = int(match[2] or first)
                    if first <= last <= source_lengths[target]:
                        continue
                errors.append(f"{location}: missing anchor in {target}")
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Markdown links checked: {checked} in {len(documents)} files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
