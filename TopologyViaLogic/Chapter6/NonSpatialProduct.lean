module

public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Irrational
public import TopologyViaLogic.Chapter6.Product
public import TopologyViaLogic.Chapter6.Sublocale

/-!
# Section 6.4: a product of spatial systems that is not spatial

The book remarks that a topological product of spatial systems need not be spatial, and refers to
the literature for examples. Here is a short one: if `A` and `B` are disjoint dense subsets of a
nonempty Hausdorff space, then the topological product of `A` and `B` is not spatial. In
particular this holds for the rationals and the irrationals in the real line.

The opens `U ⊗ V` with `U` and `V` disjoint cover every pair of points. On the other hand, `A` and
`B` both contain, as sublocales, the locale of regular opens of the whole space (see Exercise 3).
There `U ⊓ V` is `false` for such `U` and `V`, so the join of these `U ⊗ V` is not `true`.
-/

@[expose] public section

open Order TopologicalSpace

universe u

namespace TopologyViaLogic

/-- Double negation is a nucleus (Exercise 3 of Chapter 6). Its fixpoints are the regular opens. -/
def doubleNegNucleus (A : Type u) [Frame A] : Nucleus A where
  toFun a := aᶜᶜ
  map_inf' := compl_compl_inf_distrib
  idempotent' a := (compl_compl_compl aᶜ).le
  le_apply' _ := le_compl_compl

theorem doubleNegNucleus_restrict_le_iff {A : Type u} [Frame A] {a b : A} :
    (doubleNegNucleus A).restrict a ≤ (doubleNegNucleus A).restrict b ↔ Disjoint a bᶜ := by
  rw [← le_kerNucleus_iff, kerNucleus_restrict]
  exact le_compl_iff_disjoint_right

theorem doubleNegNucleus_restrict_bot_ne_top {A : Type u} [Frame A] [Nontrivial A] :
    (doubleNegNucleus A).restrict ⊥ ≠ (doubleNegNucleus A).restrict ⊤ := fun h =>
  bot_ne_top (α := A) <| by
    have := doubleNegNucleus_restrict_le_iff.1 h.ge
    rwa [compl_bot, disjoint_self, eq_comm] at this

section Dense

variable {X : Type u} [TopologicalSpace X]

/-- The restriction of opens to a subspace. -/
def restrictOpens (A : Set X) : FrameHom (Opens X) (Opens A) :=
  Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩

theorem restrictOpens_surjective (A : Set X) : Function.Surjective (restrictOpens A) := by
  rintro ⟨_, U, hU, rfl⟩
  exact ⟨⟨U, hU⟩, rfl⟩

/-- The locale of regular opens of `X` is a sublocale of every dense subspace. -/
theorem _root_.Dense.imageLE_doubleNegNucleus {A : Set X} (hA : Dense A) :
    ImageLE (restrictOpens A) (doubleNegNucleus (Opens X)).restrict := by
  refine (imageLE_iff_le (restrictOpens_surjective A)).2 fun U V h => ?_
  refine doubleNegNucleus_restrict_le_iff.2 (disjoint_iff.2 (Opens.ext ?_))
  refine Set.not_nonempty_iff_eq_empty.1 fun hne => ?_
  obtain ⟨x, hx, hxA⟩ := hA.inter_open_nonempty _ (U ⊓ Vᶜ).isOpen hne
  have hV : x ∈ V := @h ⟨x, hxA⟩ hx.1
  have : x ∈ V ⊓ Vᶜ := ⟨hV, hx.2⟩
  rwa [inf_compl_self] at this

namespace TopSystem

/-- The topological product of two disjoint dense subspaces of a nonempty Hausdorff space is not
spatial. -/
theorem not_isSpatial_prod_of_dense [T2Space X] [Nonempty X] {A B : Set X} (hA : Dense A)
    (hB : Dense B) (hAB : Disjoint A B) : ¬ (prod (ofSpace A) (ofSpace B)).IsSpatial := by
  intro h
  let κ := {p : Opens X × Opens X // Disjoint p.1 p.2}
  let c : Tensor (Opens A) (Opens B) :=
    ⨆ p : κ, tmul (restrictOpens A p.1.1) (restrictOpens B p.1.2)
  have hc : c = ⊤ := by
    refine top_le_iff.1 (h.le_of_forall_sat fun ⟨x, y⟩ _ => ?_)
    refine (prod_sat_iSup (D := ofSpace A) (E := ofSpace B) x y _ _).2 ?_
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation (hAB.ne_of_mem x.2 y.2)
    refine ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), disjoint_iff.2 (Opens.ext ?_)⟩, hx, hy⟩
    exact Set.disjoint_iff_inter_eq_empty.1 hUV
  obtain ⟨f, hf⟩ := hA.imageLE_doubleNegNucleus
  obtain ⟨g, hg⟩ := hB.imageLE_doubleNegNucleus
  have hbot : tensorLift f g c = ⊥ := by
    refine (map_iSup (tensorLift f g) _).trans (iSup_eq_bot.2 fun p => ?_)
    rw [tensorLift_tmul]
    refine (congrArg₂ (· ⊓ ·) (DFunLike.congr_fun hf p.1.1) (DFunLike.congr_fun hg p.1.2)).trans ?_
    rw [← map_inf, disjoint_iff.1 p.2, map_bot]
  refine doubleNegNucleus_restrict_bot_ne_top (A := Opens X) ?_
  rw [map_bot, map_top, ← hbot, hc, map_top]

/-- Section 6.4: the topological product of the rationals and the irrationals is not spatial. -/
theorem not_isSpatial_prod_rat_irrational :
    ¬ (prod (ofSpace (Set.range ((↑) : ℚ → ℝ))) (ofSpace {x : ℝ | Irrational x})).IsSpatial :=
  not_isSpatial_prod_of_dense Rat.denseRange_cast dense_irrational
    (Set.disjoint_left.2 fun _ hx h => h hx)

/-- Section 6.4: a topological product of spatial systems need not be spatial, even if they are
also localic. -/
theorem exists_not_isSpatial_prod : ∃ D E : TopSystem.{0, 0}, D.IsSpatial ∧ D.IsLocalic ∧
    E.IsSpatial ∧ E.IsLocalic ∧ ¬ (prod D E).IsSpatial :=
  have h (Y : Set ℝ) : (ofSpace Y).IsLocalic :=
    isLocalic_ofSpace_iff.2 (isSober_iff.2 ⟨inferInstance, inferInstance⟩)
  ⟨_, _, isSpatial_ofSpace _, h _, isSpatial_ofSpace _, h _, not_isSpatial_prod_rat_irrational⟩

end TopSystem

end Dense

end TopologyViaLogic
