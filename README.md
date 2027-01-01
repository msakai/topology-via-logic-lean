# Topology via Logic in Lean 4

A formalization in [Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4) of the book

> Steven Vickers, *Topology via Logic*, Cambridge Tracts in Theoretical Computer Science 5,
> Cambridge University Press, 1989.

> [!WARNING]
> **This formalization has not been sufficiently reviewed by humans.** The definitions, statements,
> proofs and documentation were written almost entirely by an AI system (Claude, by Anthropic).
>
> Lean checks that the proofs are correct. It does **not** check that the definitions and theorems
> say what the book says, or what their docstrings claim. Before you rely on a result, read its
> statement and the definitions it uses. Reports of mistakes are welcome.

This is an independent project. It is not affiliated with or endorsed by the author or the publisher
of the book. The repository does not contain the text of the book, and is best read next to it.

## What is formalized

The central notion is a *topological system*: a set of points, a frame of opens, and a relation that
says which points satisfy which opens. Topological spaces and locales are both special cases. The
main text of Chapters 5 to 12 is formalized, apart from the exceptions listed below. All names in the
table are in the namespace `TopologyViaLogic`.

| Chapter | Contents | Some main results |
|---|---|---|
| 3 | The frame of bit streams, presented by observations of bits | `isPresentedBy_kahnRel` |
| 4 | Presentations of frames, coverages and `C`-ideals | `Fr.existsUnique_lift`, `isPresentedBy_cIdeal` |
| 5 | Topological systems, spatialization, localification, sobriety | `TopSystem.existsUnique_spat_factor`, `TopSystem.existsUnique_loc_factor`, `isLocalic_kahn` |
| 6 | Sublocales, sums and products, Cantor space, connectedness | `frameImageIso`, `isPresentedBy_assemblyRel`, `TopSystem.existsUnique_prodLift`, `TopSystem.exists_not_isSpatial_prod`, `cantorHomeoPi` |
| 7 | Specialization order, directed disjunctions, Scott topology | `spec_scottSystem_iff` |
| 8 | Compactness, the Hofmann–Mislove theorem, function spaces | `TopSystem.IsLocalic.hofmannMislove`, `TopSystem.funPointEquiv` |
| 9 | Spectral locales, Stone duality, patch and Lawson topologies | `TopSystem.spectralAlgebraicEquivalence`, `TopSystem.stoneEquivalence` |
| 10 | Scott domains, strongly algebraic locales (SFP), domain equations | `TopSystem.IsScottDomain.funSpace`, `TopSystem.IsStronglyAlgebraic.funSpace`, `TopSystem.IsSpectralAlgebraic.isStronglyAlgebraic_iff` |
| 11 | Upper, lower and Plotkin power locales, lists | `TopSystem.isScottDomain_smyth`, `TopSystem.IsSpectralAlgebraic.isScottDomain_hoare`, `TopSystem.IsSpectralAlgebraic.plotkin` |
| 12 | Spectra of rings: Pierce, Zariski and Cohn's field spectrum | `TopSystem.isSpectral_quantaleSpectrum`, `TopSystem.isSpectral_zariskiSpectrum` |

Not formalized:

- most of the exercises. The exceptions include Exercises 1 to 12 of Chapter 6, Exercise 5 of
  Chapter 7, and Exercise 3 and most of Exercises 7 to 13 and 15 of Chapter 10. The solution of
  domain equations depends on the latter;
- the general theory of algebras in Sections 4.1 to 4.3, which is treated for frames only;
- Chapter 3 beyond what the later chapters need (Mathlib has most of the order theory), including the
  examples of flat domains and function spaces in Section 3.7;
- informal passages, and theorems that the book quotes without proof, such as Cohn's theorem on prime
  matrix ideals.

[PLAN.md](PLAN.md) (in Japanese) gives the status of each section, with the files and the deviations
from the book.

## Differences from the book

- Satisfaction is stored as a frame homomorphism `Ω → Prop` for each point. `TopSystem.ofRel` gives
  the relational form of Definition 5.1.1.
- Several results are proved in greater generality, or by a different argument. The docstrings say
  so.
- Three statements were corrected. In Definition 6.1.1, the subspace topology is the coarsest (not the
  finest) one that makes the inclusion continuous. In Proposition 9.3.5, the locale has to be spectral
  algebraic, not just spectral, for the decomposition to exist. Theorem 8.3.6 needs the hypothesis
  `x ≤ y`, since a function on an empty interval has no maximum.

## Building

Install [elan](https://github.com/leanprover/elan), then run

```sh
lake exe cache get   # downloads the compiled Mathlib
lake build
```

`scripts/check.sh` runs the build together with the other checks, including an audit of axioms. The
library contains no `sorry` and depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Reading the source

Each file in [TopologyViaLogic/](TopologyViaLogic) covers a section or topic of the book, and the
docstrings give the numbers of the definitions and theorems. To find a result, search for its number:

```sh
grep -rn "Theorem 8.2.5" TopologyViaLogic
```

Good starting points are [Chapter5/System.lean](TopologyViaLogic/Chapter5/System.lean) for the basic
definitions, and
[Chapter8/HofmannMislove.lean](TopologyViaLogic/Chapter8/HofmannMislove.lean) for a self-contained
theorem.

Contributions, and reviews of the statements against the book in particular, are welcome. See
[AGENTS.md](AGENTS.md) for the conventions.

## License

Released under the Apache License 2.0; see [LICENSE](LICENSE).
