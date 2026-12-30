---
name: compare-with-book
description: Check that the Lean definitions and statements express those of the book (Vickers, Topology via Logic), and report or fix the differences. Use when asked to review, audit or compare formalized content with the book, or before calling a section or chapter done.
---

# Comparing the formalization with the book

A successful build says nothing about whether a statement is the one in the book. This procedure
compares the statements by reading. It needs a private scan under `book/` (see `scripts/book.py`).
Without one, say so and stop: do not compare from memory.

## Procedure

1. Read `README.md`, and `PLAN.md` from the status table to the end. The differences recorded there
   are known. Note also what they claim to be done or not started: those claims are checked too.
2. Run `scripts/check.sh`, so that only the statements are in question.
3. Run `scripts/book.py items`. It lists numbered items whose number occurs in no Lean file. Some are
   out of scope, or present without their number. OCR misses some headings, so the list is not
   complete either.
4. Take one chapter at a time:
   - `scripts/statements.py TopologyViaLogic/ChapterN > FILE`, with FILE outside the repository. Read
     all of it, in pieces small enough that the output is not truncated.
   - `scripts/book.py images FIRST-LAST`, then look at the page images. Use `scripts/book.py text`
     only to find a page: OCR turns `≤` into `<` and loses `⊑`, `□`, `◇` and `Ω`.
   - Compare every numbered item, the remarks between them, and the claims at the ends of sections.
   - Write the findings down before going on to the next chapter.
5. Check each finding again in the source and on the page image, and record file, line and page.

## What to compare

- Hypotheses: added, dropped, or stronger type classes (all finite joins instead of one given join).
- Definitions: whether the form of the book is used. If another one is, whether the equivalence is
  proved in *both* directions.
- Every part of an item: (i), (ii), …, "moreover", finiteness, uniqueness, both round trips of a
  correspondence.
- Lists in the running text ("closed under …", "preserved by all …"): each entry separately.
- Case distinctions in the text, such as finite and infinite: a theorem for each case.
- Direction of orders: `D.Spec`, `⤳`, `ᵒᵈ`, and finer or coarser topologies.
- Docstrings: whether the number, the hypotheses and the terminology fit the statement below.
- `PLAN.md` against the code, in both directions: also things proved but listed as not started.

## Before reporting

- Before calling a result missing, search all chapters for its content, not only for its number. The
  general form may be in a later chapter under another name.
- Keep apart: missing, different, documented only in a docstring, and errors in `PLAN.md`. Say when a
  difference corrects the book.
- State what was not checked (usually the proofs).
- Describe the book in your own words. Its text, OCR output and page images stay out of the
  repository; `book/` is ignored by git.
- A comparison does not include fixing what it finds, unless that was asked for.
