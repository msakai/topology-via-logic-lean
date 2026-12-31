# Comparison of the formalization with the book

This report lists differences between the Lean files and Vickers, *Topology via Logic*, that
`README.md` and `PLAN.md` do not mention. It describes commit `38d4411`. Page numbers are those of
the book (corrected reprint).

Pull request #1 (Exercises 1 to 12 of Chapter 6) was open at that commit and is not covered. It
settles C1 and the row on Example 5.4.4 in section D, and it moves `doubleNegNucleus` to another file.

## Summary

- No definition or theorem was found that contradicts the book, and no numbered result was found to
  be claimed in a form that is mathematically wrong.
- Four statements of the book are missing although the status table does not say so (A1 to A4).
- Three numbered items are stated in a form that differs from the book (B1 to B3).
- `PLAN.md` disagrees with the code in three places (C1 to C3).
- The remaining differences are minor (section D), or already explained in a docstring (section E).
- No differences to report were found in Chapter 7.

## Method and limits

- The definitions and the statements of the theorems were extracted from every file under
  `TopologyViaLogic/` and compared by reading, chapter by chapter, with the page images of the book.
  Proofs were not compared line by line; a different proof is listed only where it was noticed.
- `scripts/check.sh` passes: the build has no warnings, and the audit of 4558 declarations finds only
  `propext`, `Classical.choice` and `Quot.sound`. So the statements are proved; this report is about
  whether they are the statements of the book.
- "Missing" means that neither reading the statements nor a text search found the result. The reasons
  given for why a missing result should be easy were not checked in Lean.
- Not listed: anything stated in `README.md` or `PLAN.md`, exercises (unless the documents and the
  code disagree about them), informal passages, and harmless generalizations such as preorders
  instead of posets.

## A. Statements of the book that are missing

**A1. Lemma 6.2.7.1 (p. 74).** The lemma says that the cover relations used in the proof of Theorem
6.2.7 form a coverage. It has no counterpart. `isNucleusOf_iff`
(`TopologyViaLogic/Chapter6/Sublocale.lean:214`) proves the theorem with the quotient frame of
Mathlib's `Nucleus` instead of a coverage. `PLAN.md` marks Section 6.2 as done and does not mention
the changed proof or the omitted lemma.

**A2. Scott domains and separated sums (p. 146, also Exercise 6 of Chapter 10).** The book lists
separated sums `(D + E)⊥` among the constructions that preserve Scott domains. The code has products,
lifting, coalesced sums and function spaces (`TopologyViaLogic/Chapter10/ScottDomains.lean:379-438`),
but not separated sums. The result does not follow by composing the existing ones, because a disjoint
sum of Scott domains is in general not a Scott domain. `PLAN.md` lists the four cases that are proved
without saying that this one is absent.

**A3. Second countability (p. 127, end of Section 9.4).** The book remarks that all its domain
constructions preserve a countable basis. This is proved only for countable limits
(`TopologyViaLogic/Chapter10/InverseLimit.lean:212`) and countable bilimits
(`TopologyViaLogic/Chapter10/SFP.lean:45`), not for lifting, products, sums, function spaces or the
power domains.

**A4. Infinite lists and `□a` (pp. 177-178).** According to the book, a list satisfies `□a` only if it
is terminated and finite. The code covers terminated lists (`sat_foldr_box`,
`TopologyViaLogic/Chapter11/Lists.lean:302`) and unterminated finite lists (`not_sat_foldr_box`,
line 309), but has no statement that an infinite list never satisfies `□a`. For `◇a` the general case
is present (`sat_listDia_iff`, `TopologyViaLogic/Chapter11/ListDomain.lean:258`). The readings of
`□true`, `□false` and `◇true` given on p. 178 are not stated separately either.

## B. Numbered items stated differently

**B1. Definition 4.3.4 and Proposition 4.3.5 (p. 44).** The book defines "presented by" through the
universal property. `IsPresentedBy` (`TopologyViaLogic/Chapter4/Presentation.lean:274`) says instead
that the relations hold and that the induced map from `Fr R` is bijective. Only one direction of the
equivalence is proved, `IsPresentedBy.existsUnique_lift` (line 283). The converse is missing, and so is
Proposition 4.3.5, the uniqueness of the presented algebra up to isomorphism. `PLAN.md` says that
Definition 4.3.4 was restricted to frames, but not that its form was changed.

**B2. Theorem 8.3.6 (p. 105).** `exists_forall_le_of_continuousOn`
(`TopologyViaLogic/Chapter8/Reals.lean:73`) has the hypothesis `x ≤ y`, which the statement in the
book lacks. It is needed: for `x > y` the interval is empty and there is no `z₀`. This is a small
correction of the book, so by the rule in `AGENTS.md` it should be explained in the docstring and
recorded in `PLAN.md`; neither is done.

**B3. Proposition 9.1.6 (p. 118).** The book states it for any poset, for those finite sets that have a
join. The theorem with this number, `isCompactElement_finsetSup`
(`TopologyViaLogic/Chapter9/Algebraic.lean:487`), assumes that all finite joins exist
(`SemilatticeSup`, `OrderBot`). The general form is proved, but as `isCompactElement_of_isLUB`
(`TopologyViaLogic/Chapter10/ScottDomains.lean:62`). Its docstring does not mention the proposition,
and speaks of bounded complete dcpos although the theorem needs only a preorder.

## C. Places where `PLAN.md` and the code disagree

**C1. Exercise 3 of Chapter 6.** `PLAN.md` says that the exercises of Chapter 6 are not treated.
`doubleNegNucleus` (`TopologyViaLogic/Chapter6/NonSpatialProduct.lean:30`) proves the part of
Exercise 3 that says that double negation is a nucleus, and its docstring says so.

**C2. Exercise 3 of Chapter 10.** `PLAN.md` says that Exercises 1 to 5 are not started. Exercise 3, in
the sense of strongly algebraic locales, is `IsScottDomain.isStronglyAlgebraic`
(`TopologyViaLogic/Chapter10/StronglyAlgebraic.lean:471`).

**C3. Central idempotents and decompositions (p. 182).** `PLAN.md` says that the correspondence between
central idempotents and direct product decompositions of a ring is proved. The code has maps in both
directions, but only one round trip, `ofDecomposition_decomposition`
(`TopologyViaLogic/Chapter12/Pierce.lean:162`). That a decomposition is recovered up to isomorphism
from its idempotent is not stated.

## D. Minor differences

| Item | Lean | Difference |
|---|---|---|
| Prop. 3.7.3 (p. 26) | `Chapter5/Kahn.lean` | The comparison of joins of `starts l` has no theorem or label. It is immediate from `starts_le_starts_iff` (line 252). `PLAN.md` marks Section 3.7 as done. |
| Example 5.4.4 (p. 63) | `Chapter5/Examples.lean:275` | The points of `Ω2^ω` are not identified with the infinite streams (left to the reader in the book). `TotalBits` is used only for Example 5.1.5. |
| Section 5.6 (p. 68) | none | The section has no row in the status table. The description of a system by a frame homomorphism from its opens to the subsets of its points is not formalized. |
| Def. 6.2.1 | `Chapter6/Sublocale.lean:36` | `ImageLE` is defined for all homomorphisms out of `A`; the docstring speaks of surjections. |
| Theorem 6.2.9 (p. 76) | `Chapter6/Sublocale.lean` | The isomorphisms use the opposite of the book's order throughout: `≤` on nuclei and inclusion of congruences, where the book uses `≥` and `⊇`. The two forms are equivalent. |
| Def. 9.1.3 (p. 117) | `Chapter9/Algebraic.lean:135` | The set of *all* compact elements below `x` has to be directed with join `x`. The book asks for *some* directed set of compact elements. The two are equivalent, but the equivalence is not stated. |
| Remark after Theorem 9.1.5 (p. 118) | `Chapter9/Algebraic.lean:466` | Of the three left adjoints given by `Idl`, only the one for distributive lattices is stated as a bijection of homomorphisms. |
| Prop. 9.3.5 (p. 122) | `Chapter9/Coprime.lean:305` | Finiteness of the decomposition is not in the statement; it is the separate theorem `IsIrredundant.finite` (line 138). |
| Recursion example (p. 137) | none | The factorial function as a least fixpoint is not formalized. Example 10.5.2 is. |
| "SFP domain" (p. 149) | `Chapter10/SFP.lean:257`, `Chapter10/RecursiveDomains.lean:462` | The docstrings use the term for strongly algebraic and second countable locales. The book's usage also requires a bottom. The theorems themselves are not affected. |
| Example 11.4.10 (p. 176) | `Chapter11/PlotkinUnion.lean:411` | Only the claim that all subsets are Plotkin sets is stated for this domain. The two orders in the diagram are covered by general lemmas, not computed. |

Paths in this table are relative to `TopologyViaLogic/`.

## E. Differences explained only in a docstring

`README.md` says in general terms that generalizations and different arguments are noted in the
docstrings. These are the ones found that `PLAN.md` does not record individually.

| Item | Lean | Difference |
|---|---|---|
| Prop. 6.3.3 (iii) | `Chapter6/Sum.lean:14` | Not stated, because it is the general theorem applied to spaces and locales. |
| Prop. 6.4.7 (p. 84) | `Chapter6/Product.lean:356` | The assumption that `D` and `E` are spatial is dropped. |
| Theorem 9.2.2, (i) ⇒ (ii) (p. 119) | `Chapter9/Spectral.lean:156` | The distributive lattice is the sublattice `FinitaryPart` of `Fr R`, not the lattice presented by the same generators and relations. |
| Theorem 10.5.7 (p. 145) | `Chapter10/ScottDomains.lean:329` | `D` need only be spectral algebraic. |
| Lemma 10.6.6 (ii) (p. 150) | `Chapter10/IcdClosed.lean` | Any ICD-closed sublattices containing the components are allowed, not only the generated ones. |

Paths in this table are relative to `TopologyViaLogic/`. In addition, Proposition 9.3.2 is proved for
localic instead of spatial locales (`IsLocalic.exists_coprimePoint` and the theorems after it,
`TopologyViaLogic/Chapter9/Coprime.lean:197`); the docstrings do not point this out.

## Suggested order of work

1. Documentation only: B2, B3, C1 to C3, and the note on the proof of Theorem 6.2.7 (A1).
2. Short additions: the converse in B1 with Proposition 4.3.5, A4, and Proposition 3.7.3.
3. Separate developments: A2 and A3.
