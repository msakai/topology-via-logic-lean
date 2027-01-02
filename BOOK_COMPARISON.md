# Comparison of the formalization with the book

This report lists differences between the Lean files and Vickers, *Topology via Logic*, that
`README.md` and `PLAN.md` do not mention. It describes commit `38d4411`. Page numbers are those of
the book (corrected reprint).

Exercises 1 to 12 of Chapter 6 were formalized after that commit. They were compared separately, at
commit `6563895`; see section F. Entries that have been settled since are kept and marked **Settled**.
File and line references in sections A to E are those of `38d4411`.

## Summary

- No definition or theorem was found that contradicts the book, and no numbered result was found to
  be claimed in a form that is mathematically wrong.
- Four statements of the book were missing although the status table did not say so (A1 to A4). A2
  to A4 are settled and A1 is documented.
- Three numbered items were stated in a form that differs from the book (B1 to B3, all settled).
- `PLAN.md` disagreed with the code in three places (C1 to C3, all settled).
- The remaining differences are minor (section D), or already explained in a docstring (section E).
- No differences to report were found in Chapter 7.
- Exercises 1 to 12 of Chapter 6 agree with the book, apart from two small gaps (section F).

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
the changed proof or the omitted lemma. **Documented:** both are now explained in the docstring and in
`PLAN.md`. The lemma itself is still missing.

**A2. Scott domains and separated sums (p. 146, also Exercise 6 of Chapter 10).** The book lists
separated sums `(D + E)⊥` among the constructions that preserve Scott domains. The code has products,
lifting, coalesced sums and function spaces (`TopologyViaLogic/Chapter10/ScottDomains.lean:379-438`),
but not separated sums. The result does not follow by composing the existing ones, because a disjoint
sum of Scott domains is in general not a Scott domain. `PLAN.md` lists the four cases that are proved
without saying that this one is absent. **Settled:** `IsScottDomain.sepSum`, and
`not_isScottDomain_add` for the remark that disjoint sums do not preserve Scott domains. In Exercise
6 only the coalesced sum of strongly algebraic locales remains, as `PLAN.md` now says.

**A3. Second countability (p. 127, end of Section 9.4).** The book remarks that all its domain
constructions preserve a countable basis. This is proved only for countable limits
(`TopologyViaLogic/Chapter10/InverseLimit.lean:212`) and countable bilimits
(`TopologyViaLogic/Chapter10/SFP.lean:45`), not for lifting, products, sums, function spaces or the
power domains. **Settled:** `TopologyViaLogic/Chapter10/Countability.lean` and
`TopologyViaLogic/Chapter11/Countability.lean` treat all of them, and the domain of lists.

**A4. Infinite lists and `□a` (pp. 177-178).** According to the book, a list satisfies `□a` only if it
is terminated and finite. The code covers terminated lists (`sat_foldr_box`,
`TopologyViaLogic/Chapter11/Lists.lean:302`) and unterminated finite lists (`not_sat_foldr_box`,
line 309), but has no statement that an infinite list never satisfies `□a`. For `◇a` the general case
is present (`sat_listDia_iff`, `TopologyViaLogic/Chapter11/ListDomain.lean:258`). The readings of
`□true`, `□false` and `◇true` given on p. 178 are not stated separately either. **Settled:**
`sat_listBox_iff` characterizes the lists that satisfy `□a`, for every solution of the domain equation;
`sat_listBox_top_iff`, `sat_listBox_bot_iff` and `sat_listDia_top_iff` give the three readings, and
`not_sat_listBox_of_infinite` is the case of infinite lists.

## B. Numbered items stated differently

**B1. Definition 4.3.4 and Proposition 4.3.5 (p. 44).** The book defines "presented by" through the
universal property. `IsPresentedBy` (`TopologyViaLogic/Chapter4/Presentation.lean:274`) says instead
that the relations hold and that the induced map from `Fr R` is bijective. Only one direction of the
equivalence is proved, `IsPresentedBy.existsUnique_lift` (line 283). The converse is missing, and so is
Proposition 4.3.5, the uniqueness of the presented algebra up to isomorphism. `PLAN.md` says that
Definition 4.3.4 was restricted to frames, but not that its form was changed. **Settled:** the
equivalence is `isPresentedBy_iff_existsUnique`, with `A`, the generators and the models in one
universe, and Proposition 4.3.5 is `IsPresentedBy.existsUnique_orderIso`.

**B2. Theorem 8.3.6 (p. 105).** `exists_forall_le_of_continuousOn`
(`TopologyViaLogic/Chapter8/Reals.lean:73`) has the hypothesis `x ≤ y`, which the statement in the
book lacks. It is needed: for `x > y` the interval is empty and there is no `z₀`. This is a small
correction of the book, so by the rule in `AGENTS.md` it should be explained in the docstring and
recorded in `PLAN.md`; neither is done. **Settled:** both are done.

**B3. Proposition 9.1.6 (p. 118).** The book states it for any poset, for those finite sets that have a
join. The theorem with this number, `isCompactElement_finsetSup`
(`TopologyViaLogic/Chapter9/Algebraic.lean:487`), assumes that all finite joins exist
(`SemilatticeSup`, `OrderBot`). The general form is proved, but as `isCompactElement_of_isLUB`
(`TopologyViaLogic/Chapter10/ScottDomains.lean:62`). Its docstring does not mention the proposition,
and speaks of bounded complete dcpos although the theorem needs only a preorder. **Settled:** the
general theorem now carries the number, and the docstrings and `PLAN.md` say which theorem is which.

## C. Places where `PLAN.md` and the code disagree

**C1. Exercise 3 of Chapter 6.** `PLAN.md` says that the exercises of Chapter 6 are not treated.
`doubleNegNucleus` (`TopologyViaLogic/Chapter6/NonSpatialProduct.lean:30`) proves the part of
Exercise 3 that says that double negation is a nucleus, and its docstring says so. **Settled:** all of
Exercise 3 is formalized (`TopologyViaLogic/Chapter6/RegularOpens.lean`), and `PLAN.md` says so.

**C2. Exercise 3 of Chapter 10.** `PLAN.md` says that Exercises 1 to 5 are not started. Exercise 3, in
the sense of strongly algebraic locales, is `IsScottDomain.isStronglyAlgebraic`
(`TopologyViaLogic/Chapter10/StronglyAlgebraic.lean:471`). **Settled** in `PLAN.md`.

**C3. Central idempotents and decompositions (p. 182).** `PLAN.md` says that the correspondence between
central idempotents and direct product decompositions of a ring is proved. The code has maps in both
directions, but only one round trip, `ofDecomposition_decomposition`
(`TopologyViaLogic/Chapter12/Pierce.lean:162`). That a decomposition is recovered up to isomorphism
from its idempotent is not stated. **Settled:** the other round trip is
`decomposition_ofDecomposition`.

## D. Minor differences

| Item | Lean | Difference |
|---|---|---|
| Prop. 3.7.3 (p. 26) | `Chapter5/Kahn.lean` | The comparison of joins of `starts l` has no theorem or label. It is immediate from `starts_le_starts_iff` (line 252). `PLAN.md` marks Section 3.7 as done. **Settled:** `iSup_starts_le_iSup_starts_iff`. |
| Example 5.4.4 (p. 63) | `Chapter5/Examples.lean:275` | The points of `Ω2^ω` are not identified with the infinite streams (left to the reader in the book). `TotalBits` is used only for Example 5.1.5. **Settled:** `isLocalic_cantor` (`Chapter6/Cantor.lean`). |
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

## F. Exercises 1 to 12 of Chapter 6 (pp. 85-88)

The statements were compared with the page images in the same way, together with the passages that the
exercises refer to (pp. 1-2 for Exercise 8, p. 37 for Exercise 3). Nothing contradicts the book, and
the restrictions that `PLAN.md` records are accurate. Two gaps were not recorded. The first has
been filled since, and `PLAN.md` mentions the second.

| Item | Lean | Difference |
|---|---|---|
| Exercise 5 (p. 87) | `Chapter6/OpenClosed.lean` | For the question about the other descriptions of Theorem 6.2.9, `o(U)` is described as a homomorphic image (`kerNucleus_infHom`), but there is no such theorem for `c(U)` and the map `a ↦ a ⊔ U`. **Settled:** `kerNucleus_supHom`. |
| Exercise 6 (p. 87) | `Chapter6/OpenClosed.lean` | The question is open-ended. Not every operation is expressed in every description: there is nothing on `C`-ideals, joins are described only for relations and sublocales, and the implication only for nuclei and congruence preorders. |

Paths in this table are relative to `TopologyViaLogic/`. Two generalizations are harmless: Exercise 4 is
proved for any set of at least two symbols, and the bits in Exercise 11 are numbered from 0 instead
of 1. Exercises 13 and 14 are not formalized, as `PLAN.md` says.

## Suggested order of work

No separate development remains. The unsettled rows of section D are optional.
