#!/usr/bin/env python3
"""Print Lean files without proofs, for reading the statements against the book.

Usage: scripts/statements.py FILE_OR_DIRECTORY...

Docstrings, definitions and the statements of theorems are kept. The proof of a theorem and every
indented `by` block are replaced by `…`. This works on the layout of the text (top-level commands
start in column 0), not on the syntax tree, so look at the source when something seems odd.
"""
import re
import sys
from pathlib import Path

THEOREM = re.compile(r"(@\[[^\]]*\]\s*)*((private|protected|noncomputable|nonrec|local|scoped)\s+)*"
                     r"(theorem|lemma)\b")
# `haveI := …` and the like occur in statements; their `:=` does not start the proof.
BINDING = re.compile(r"\b(haveI|letI|have|let)\b[^;]*$")
OPEN, CLOSE = "([{⟨", ")]}⟩"


def commands(text):
    """Split a file into top-level commands and comment blocks, each a list of lines."""
    block, depth = [], 0
    for line in text.split("\n"):
        starts = depth == 0 and line[:1].strip() and line[0] not in "·|)]}⟩"
        if starts and block:
            yield block
            block = []
        block.append(line)
        depth = max(0, depth + line.count("/-") - line.count("-/"))
    if block:
        yield block


def statement(lines):
    """Cut a theorem at the start of its proof."""
    out, depth = [], 0
    for number, line in enumerate(lines):
        if number and depth == 0 and line.lstrip().startswith("| "):
            return out + ["  …"]
        for k, char in enumerate(line):
            if char in OPEN:
                depth += 1
            elif char in CLOSE:
                depth -= 1
            elif depth == 0 and line.startswith(":=", k) and not BINDING.search(line[:k]):
                return out + [line[:k].rstrip() + " := …"]
        out.append(line)
        if depth == 0 and re.search(r"\bwhere$", line):
            return out[:-1] + [line + " …"]
    return out


def shorten(lines):
    """Drop the indented block after a final `by`."""
    out, limit = [], None
    for line in lines:
        indent = len(line) - len(line.lstrip())
        if limit is not None:
            if not line.strip() or indent > limit:
                continue
            limit = None
        if re.search(r"\bby$", line):
            limit = indent
            line += " …"
        out.append(line)
    return out


def main(arguments):
    if not arguments or arguments[0] in ("-h", "--help"):
        sys.exit(__doc__)
    for argument in map(Path, arguments):
        if not argument.exists():
            sys.exit(f"{argument}: no such file or directory")
        for path in sorted(argument.rglob("*.lean")) if argument.is_dir() else [argument]:
            print(f"#### {path}")
            for block in commands(path.read_text(encoding="utf-8")):
                if re.match(r"(public )?import\b", block[0]):
                    continue
                if THEOREM.match(block[0]):
                    block = statement(block)
                elif not block[0].startswith("/-"):
                    block = shorten(block)
                print("\n".join(line for line in block if line.strip()))


if __name__ == "__main__":
    main(sys.argv[1:])
