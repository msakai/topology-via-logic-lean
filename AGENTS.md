# Guide for agents and contributors

This repository formalizes Steven Vickers, *Topology via Logic* (Cambridge Tracts in Theoretical
Computer Science 5, Cambridge University Press, 1989) in Lean 4 with Mathlib. `README.md` gives an
overview. `PLAN.md` (in Japanese) records the design decisions and the detailed status of each
section; update it whenever the status of a section changes.

## Commands

```sh
lake exe cache get               # once, to download the compiled Mathlib
lake build                       # build everything
lake env lean path/to/File.lean  # check one file; its imports must have been built
scripts/check.sh                 # all checks; must pass before every commit
scripts/statements.py PATH       # print files without proofs, to read the statements
scripts/book.py                  # text and images of pages of a private scan; items not covered
```

`scripts/check.sh` checks that the root file imports every module, that the words `sorry`, `axiom`
and `native_decide` do not occur (not even in comments), that lines have at most 100 characters,
that the build gives no warnings, and that only the axioms `propext`, `Classical.choice` and
`Quot.sound` are used (`scripts/Audit.lean`).

## The book

- The book is under copyright. Never commit its text, scans or OCR output (`/book/` is ignored), and
  do not copy its prose into docstrings: describe the content in your own words and give the number.
- The numbering is that of the corrected reprint, in which Definition 12.2.4 and Theorem 12.2.7
  differ from the first printing.
- If you work from a scan, check every formula against the page image. OCR confuses `∈`, `⊑`, `□`,
  `◇`, `Ω` and similar symbols.
- If a statement in the book seems wrong, do not change it silently. State what is true, explain the
  difference in the docstring, and record it in `PLAN.md`.

## Design

- `TopSystem` consists of points `pt`, a frame of opens `Ω`, and satisfaction as a frame homomorphism
  `sat : pt → FrameHom Ω Prop` for each point (Section 5.6 of the book).
- Presentations: `Fr R` is a quotient of the free frame, and `IsPresentedBy R γ` says that a given
  frame is presented by `R`. Use the universal property rather than the construction.
- Give the definitions of the book themselves, and prove that they agree with the notions of Mathlib
  where these exist. Reuse Mathlib for the proofs of standard results.
- Logic is classical. Prove universal properties directly (`∃!`, `Equiv`) first; categorical
  statements come on top of them (see `Chapter9/Categories.lean`).
- A lemma belongs to the chapter of the notions it is about, not to the place where it is first
  needed. Before adding a general lemma, search the earlier chapters and Mathlib for it.
- A file may import only files of the same or earlier chapters.

## Conventions

- One file per section or topic: `TopologyViaLogic/ChapterN/Topic.lean`. Every new file must be added
  to `TopologyViaLogic.lean`.
- Files start with `module`, use `public import`, and have `@[expose] public section` after the module
  docstring.
- Docstrings are in English. A result that is numbered in the book starts with its number, for
  example `/-- Theorem 8.2.5. … -/`. Mention every deviation from the book.
- Names follow Mathlib. `autoImplicit` is off. Keep universe levels as general as is reasonable.
- Orders: `D.Spec x y` is the `x ⊑ y` of the book. The specialization relation `x ⤳ y` of Mathlib
  goes the other way. The order on points is available as the local instance `specPreorder`; do not
  make it global.
- Some constructions (`ofSpace`, `prod`, `funSpace`, …) do not unfold in `rw` and `simp`. Use
  `change`, a type ascription, or `.trans` when a rewrite fails on terms that look equal.

## Commits and pull requests

- Do not push to `main` directly. Make every change on a branch and open a pull request, unless the
  maintainer asks for a direct commit. Keep each pull request to one topic, such as the exercises of
  one chapter, and include the updates of `README.md` and `PLAN.md` that belong to it.
- Write the title and the description of a pull request in English. Say which numbered items of the
  book are covered, what is left out, and where a statement deviates from the book.
- CI must pass before a pull request is merged. Merging is up to the maintainer.
- Commit only when `scripts/check.sh` passes. Keep each commit to one topic, with an English message
  in the imperative mood.
- Do not weaken, rename or delete existing results without saying so in the commit message.
- A successful build shows that the proofs are correct, not that the definitions and statements
  express those of the book. Compare them with the book before you call a section done, following
  `.claude/skills/compare-with-book/SKILL.md`.
