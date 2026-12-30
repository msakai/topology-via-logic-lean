#!/usr/bin/env python3
"""Look things up in a private scan of the book. Nothing this prints or writes may be committed.

Usage: scripts/book.py text PAGE...     print the text layer (OCR: do not trust the formulas)
       scripts/book.py images PAGE...   write page images to book/pages/ and print their paths
       scripts/book.py items            list numbered items whose number occurs in no Lean file

PAGE is a page number of the book, or a range such as 134-149. The scan is the file in the
environment variable BOOK_PDF, by default `book/Topology via Logic.pdf`. In that file page p of the
book is page p + 17 of the PDF; set BOOK_OFFSET for another scan.
Needs `pdftotext` and `pdftoppm` (poppler).
"""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PDF = Path(os.environ.get("BOOK_PDF", ROOT / "book" / "Topology via Logic.pdf"))
OFFSET = int(os.environ.get("BOOK_OFFSET", "17"))
PAGES = ROOT / "book" / "pages"
ITEM = re.compile(r"^\W*(Definition|Proposition|Theorem|Lemma|Corollary|Example)\s+"
                  r"(\d+\.\d+\.\d+(?:\.\d+)?)\b", re.M)


def parse(arguments):
    pages = []
    for argument in arguments:
        first, _, last = argument.partition("-")
        pages += range(int(first), int(last or first) + 1)
    return pages


def text():
    """The text of all pages; index 0 is the first page of the PDF."""
    result = subprocess.run(["pdftotext", "-layout", str(PDF), "-"], check=True,
                            capture_output=True)
    return result.stdout.decode("utf-8", "replace").split("\f")


def image(page):
    target = PAGES / f"{page:03}"
    if not target.with_suffix(".png").exists():
        subprocess.run(["pdftoppm", "-png", "-gray", "-singlefile", "-scale-to", "1400",
                        "-f", str(page + OFFSET), "-l", str(page + OFFSET), str(PDF), str(target)],
                       check=True)
    return target.with_suffix(".png")


def items():
    lean = "\n".join(p.read_text(encoding="utf-8") for p in
                     sorted((ROOT / "TopologyViaLogic").rglob("*.lean")))
    for index, page in enumerate(text()):
        for kind, number in ITEM.findall(page):
            if not re.search(rf"(?<![\d.]){re.escape(number)}(?!\.?\d)", lean):
                print(f"p. {index + 1 - OFFSET}: {kind} {number}")


def main(arguments):
    if not arguments or arguments[0] not in ("text", "images", "items"):
        sys.exit(__doc__)
    if not PDF.exists():
        sys.exit(f"{PDF} not found; set BOOK_PDF")
    command, pages = arguments[0], parse(arguments[1:])
    if command == "items":
        items()
    elif not pages:
        sys.exit(__doc__)
    elif command == "text":
        content = text()
        for page in pages:
            print(f"===== p. {page}\n{content[page + OFFSET - 1]}")
    else:
        PAGES.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(4) as pool:
            print(*pool.map(image, pages), sep="\n")


if __name__ == "__main__":
    main(sys.argv[1:])
