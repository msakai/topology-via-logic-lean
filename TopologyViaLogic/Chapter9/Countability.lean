module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Birkhoff
public import TopologyViaLogic.Chapter9.StoneDuality

/-!
# Section 9.4: finiteness, second countability and `ω`-algebraicity
-/

@[expose] public section

open Order TopologicalSpace

universe u v w u₁ v₁

namespace TopologyViaLogic

section FinitePoset

variable {X : Type u} [Preorder X] [Finite X]

/-- A directed subset of a finite poset has a greatest element. -/
theorem exists_isGreatest_of_directedOn {S : Set X} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) : ∃ m, IsGreatest S m := by
  obtain ⟨m, hm, h⟩ := nonempty_and_directedOn_iff.1 ⟨hne, hd⟩ S.toFinite.toFinset (by simp)
  exact ⟨m, hm, fun y hy => h y (by simpa using hy)⟩

theorem isCompactElement_of_finite (x : X) : IsCompactElement x := by
  intro S u hne hd hu hxu
  obtain ⟨m, hm⟩ := exists_isGreatest_of_directedOn hne hd
  exact ⟨m, hm.1, hxu.trans (hu.2 hm.2)⟩

theorem isAlgebraicDcpo_of_finite : IsAlgebraicDcpo X where
  dcpo _ hne hd := let ⟨m, hm⟩ := exists_isGreatest_of_directedOn hne hd; ⟨m, hm.isLUB⟩
  nonempty x := ⟨x, isCompactElement_of_finite x, le_rfl⟩
  directed x _ hk _ hl := ⟨x, ⟨isCompactElement_of_finite x, le_rfl⟩, hk.2, hl.2⟩
  isLUB x := ⟨fun _ hk => hk.2, fun _ hy => hy ⟨isCompactElement_of_finite x, le_rfl⟩⟩

theorem twoThirdsSFP_of_finite : TwoThirdsSFP X := fun S =>
  ⟨(Set.toFinite {u | ∀ s ∈ S, s ≤ u}).toFinset, fun m hm => by simpa using hm,
    fun u hu => ⟨u, by simpa using hu, le_rfl⟩⟩

/-- On a finite poset the Scott open sets are the upper sets. -/
theorem isScottOpen_iff_isUpperSet {U : Set X} : IsScottOpen U ↔ IsUpperSet U :=
  ⟨fun h => h.upper, fun h => ⟨h, fun S hne hd x hx hxU => by
    obtain ⟨m, hm⟩ := exists_isGreatest_of_directedOn hne hd
    exact ⟨m, hm.1, h (hx.2 hm.2) hxU⟩⟩⟩

/-- On a finite poset the Scott continuous functions are the monotone ones. -/
theorem upperScottContinuous_iff_monotone {Y : Type v} [Preorder Y] {f : X → Y} :
    UpperScottContinuous f ↔ Monotone f := by
  refine ⟨fun h => h.monotone, fun h S hne hd x hx => ?_⟩
  obtain ⟨m, hm⟩ := exists_isGreatest_of_directedOn hne hd
  refine ⟨?_, fun y hy => (h (hx.2 hm.2)).trans (hy ⟨m, hm.1, rfl⟩)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h (hx.1 hy)

end FinitePoset

namespace TopSystem

attribute [local instance] specPreorder

section FiniteLocale

variable {D : TopSystem.{u, v}}

/-- Proposition 9.4.1: finite locales, those with a finite frame of opens, are spectral
algebraic. -/
theorem IsLocalic.isSpectralAlgebraic_of_finite [Finite D.Ω] (hD : D.IsLocalic) :
    D.IsSpectralAlgebraic where
  localic := hD
  coherent :=
    { sSup_compactsBelow := fun a => le_antisymm (sSup_le fun _ hk => hk.2)
        (le_sSup ⟨isCompactElement_of_finite a, le_rfl⟩)
      top_compact := isCompactElement_of_finite _
      inf_compact := fun _ _ _ _ => isCompactElement_of_finite _ }
  exists_coprimes a _ := by
    obtain ⟨S, h, hS⟩ := exists_supIrred_decomposition a
    exact ⟨S, fun p hp => isCompletelyCoprime_iff.2 ⟨isCompactElement_of_finite p,
      isCoprimeElem_iff_supPrime.2 (supPrime_iff_supIrred.2 (hS hp))⟩, h⟩

theorem IsLocalic.finite_pt [Finite D.Ω] (hD : D.IsLocalic) : Finite D.pt :=
  Finite.of_injective (fun x (a : D.Ω) => D.sat x a) fun _ _ h =>
    (isLocalic_iff_bijective.1 hD).1 (DFunLike.ext _ _ fun a => congrFun h a)

instance {X : Type u} [Preorder X] [Finite X] : Finite (scottSystem X).Ω :=
  letI := Topology.scott X Set.univ
  Finite.of_injective (α := Opens X) (fun U => (U : Set X)) SetLike.coe_injective

/-- Theorem 9.4.2, Stone duality for finite locales, on objects: a system is a finite locale iff
it is a finite poset with its Scott (equivalently Alexandrov) topology. -/
theorem isLocalic_and_finite_iff_exists {D : TopSystem.{u, u}} : D.IsLocalic ∧ Finite D.Ω ↔
    ∃ (X : Type u) (_ : PartialOrder X), Finite X ∧ Nonempty (Homeo D (scottSystem X)) := by
  constructor
  · rintro ⟨hD, _⟩
    exact ⟨D.pt, hD.specPartialOrder, hD.finite_pt,
      ⟨hD.isSpectralAlgebraic_of_finite.homeoScott⟩⟩
  · rintro ⟨X, _, _, ⟨h⟩⟩
    have hX : (scottSystem X).IsSpectralAlgebraic :=
      isAlgebraicDcpo_of_finite.isSpectralAlgebraic twoThirdsSFP_of_finite
    exact ⟨(hX.of_homeo h).localic, .of_injective _ h.orderIso.symm.injective⟩

/-- Theorem 9.4.2 on morphisms. -/
noncomputable def IsLocalic.finiteHomEquiv {E : TopSystem.{u₁, v₁}} [Finite D.Ω] [Finite E.Ω]
    (hD : D.IsLocalic) (hE : E.IsLocalic) : Hom D E ≃ (D.pt →o E.pt) :=
  haveI := hD.finite_pt
  (hD.isSpectralAlgebraic_of_finite.homEquiv hE.isSpectralAlgebraic_of_finite).trans
    { toFun := fun f => ⟨f.1, upperScottContinuous_iff_monotone.1 f.2⟩
      invFun := fun f => ⟨f, upperScottContinuous_iff_monotone.2 f.monotone⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end FiniteLocale

/-- Definition 9.4.3: the frame of opens has a countable basis. -/
def IsSecondCountable (D : TopSystem.{u, v}) : Prop :=
  ∃ B : Set D.Ω, B.Countable ∧ ∀ a, ∃ S ⊆ B, sSup S = a

/-- A countable set of opens is a basis if it suffices to test inequalities between opens on it. -/
theorem isSecondCountable_iff_le {D : TopSystem.{u, v}} : D.IsSecondCountable ↔
    ∃ B : Set D.Ω, B.Countable ∧ ∀ a b : D.Ω, (∀ c ∈ B, c ≤ a → c ≤ b) → a ≤ b := by
  constructor
  · rintro ⟨B, hB, h⟩
    refine ⟨B, hB, fun a b hab => ?_⟩
    obtain ⟨S, hS, rfl⟩ := h a
    exact sSup_le fun c hc => hab c (hS hc) (le_sSup hc)
  · rintro ⟨B, hB, h⟩
    exact ⟨B, hB, fun a => ⟨{c ∈ B | c ≤ a}, Set.sep_subset _ _, le_antisymm
      (sSup_le fun c hc => hc.2) (h _ _ fun c hc hca => le_sSup ⟨hc, hca⟩)⟩⟩

theorem isSecondCountable_of_finite {D : TopSystem.{u, v}} [Finite D.Ω] : D.IsSecondCountable :=
  ⟨Set.univ, Set.toFinite _ |>.countable, fun a => ⟨{a}, Set.subset_univ _, sSup_singleton⟩⟩

/-- A frame presented by countably many generators has a countable basis: the finite meets of the
generators. -/
theorem _root_.TopologyViaLogic.IsPresentedBy.isSecondCountable {D : TopSystem.{u, v}}
    {G : Type w} [Countable G] {R : FreeFrame G → FreeFrame G → Prop} {γ : G → D.Ω}
    (hγ : IsPresentedBy R γ) : D.IsSecondCountable :=
  ⟨Set.range fun T : Finset G => T.inf γ, Set.countable_range _, fun a =>
    let ⟨_, h𝒮⟩ := hγ.eq_sSup a
    ⟨_, Set.image_subset_range _ _, h𝒮.symm⟩⟩

theorem isSecondCountable_ofSpace_iff {X : Type u} [TopologicalSpace X] :
    (ofSpace X).IsSecondCountable ↔ SecondCountableTopology X := by
  constructor
  · rintro ⟨B, hB, h⟩
    have : Opens.IsBasis (α := X) B := Opens.isBasis_iff_cover.2 fun U =>
      let ⟨S, hS, hU⟩ := h U
      ⟨S, hS, hU.symm⟩
    exact IsTopologicalBasis.secondCountableTopology this (hB.image _)
  · intro _
    obtain ⟨b, hb, _, hbasis⟩ := exists_countable_basis X
    have hcount : ({U | (U : Set X) ∈ b} : Set (Opens X)).Countable :=
      hb.preimage_of_injOn SetLike.coe_injective.injOn
    refine ⟨({U | (U : Set X) ∈ b} : Set (Opens X)), hcount, ?_⟩
    have : Opens.IsBasis {U : Opens X | (U : Set X) ∈ b} := by
      refine (congrArg IsTopologicalBasis (Set.ext fun U => ?_)).mpr hbasis
      exact ⟨fun ⟨V, hV, h⟩ => h ▸ hV, fun h => ⟨⟨U, hbasis.isOpen h⟩, h, rfl⟩⟩
    intro U
    obtain ⟨S, hS, hU⟩ := Opens.isBasis_iff_cover.1 this U
    exact ⟨S, hS, hU.symm⟩

end TopSystem

section OmegaChain

/-- Definition 9.4.4: an `ω`-chain is an ascending sequence. -/
def OmegaChain (P : Type u) [Preorder P] : Type u := {a : ℕ → P // Monotone a}

variable {P : Type u} [Preorder P]

/-- Definition 9.4.4: the preorder on `ω`-chains. -/
instance : Preorder (OmegaChain P) where
  le a b := ∀ i, ∃ j, a.1 i ≤ b.1 j
  le_refl _ i := ⟨i, le_rfl⟩
  le_trans _ _ _ h h' i :=
    let ⟨j, hj⟩ := h i
    let ⟨k, hk⟩ := h' j
    ⟨k, hj.trans hk⟩

theorem OmegaChain.le_def {a b : OmegaChain P} : a ≤ b ↔ ∀ i, ∃ j, a.1 i ≤ b.1 j := Iff.rfl

/-- If the joins of two `ω`-chains exist, `a ≤ b` is sufficient for the joins to be so related. -/
theorem OmegaChain.isLUB_mono {a b : OmegaChain P} (h : a ≤ b) {x y : P}
    (hx : IsLUB (Set.range a.1) x) (hy : IsLUB (Set.range b.1) y) : x ≤ y := by
  refine hx.2 ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := h i
  exact hj.trans (hy.1 ⟨j, rfl⟩)

theorem OmegaChain.directedOn_range (a : OmegaChain P) : DirectedOn (· ≤ ·) (Set.range a.1) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨_, ⟨max i j, rfl⟩, a.2 (le_max_left i j), a.2 (le_max_right i j)⟩

/-- The ideal generated by an `ω`-chain. -/
def OmegaChain.toIdeal (a : OmegaChain P) : Ideal P :=
  IsIdeal.toIdeal (I := {x | ∃ i, x ≤ a.1 i})
    { IsLowerSet := fun _ _ h ⟨i, hi⟩ => ⟨i, h.trans hi⟩
      Nonempty := ⟨a.1 0, 0, le_rfl⟩
      Directed := fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ => ⟨a.1 (max i j), ⟨_, le_rfl⟩,
        hi.trans (a.2 (le_max_left i j)), hj.trans (a.2 (le_max_right i j))⟩ }

theorem OmegaChain.mem_toIdeal {a : OmegaChain P} {x : P} : x ∈ a.toIdeal ↔ ∃ i, x ≤ a.1 i :=
  Ideal.mem_toIdeal _

theorem OmegaChain.toIdeal_le_toIdeal {a b : OmegaChain P} : a.toIdeal ≤ b.toIdeal ↔ a ≤ b := by
  constructor
  · exact fun h i => mem_toIdeal.1 (h (mem_toIdeal.2 ⟨i, le_rfl⟩))
  · intro h x hx
    obtain ⟨i, hi⟩ := mem_toIdeal.1 hx
    obtain ⟨j, hj⟩ := h i
    exact mem_toIdeal.2 ⟨j, hi.trans hj⟩

/-- An ideal with a countable cofinal subset is generated by an `ω`-chain. -/
theorem exists_omegaChain {I : Ideal P} {C : Set P} (hC : C.Countable) (hCI : C ⊆ I)
    (hcof : ∀ x ∈ I, ∃ c ∈ C, x ≤ c) : ∃ a : OmegaChain P, a.toIdeal = I := by
  have hne : C.Nonempty := by
    obtain ⟨x, hx⟩ := I.nonempty
    obtain ⟨c, hc, _⟩ := hcof x hx
    exact ⟨c, hc⟩
  obtain ⟨e, rfl⟩ := hC.exists_eq_range hne
  have hub (x : I) (n : ℕ) : ∃ y : I, x.1 ≤ y.1 ∧ e n ≤ y.1 := by
    obtain ⟨y, hy, h⟩ := I.directed x.1 x.2 (e n) (hCI ⟨n, rfl⟩)
    exact ⟨⟨y, hy⟩, h⟩
  choose g hg hg' using hub
  let a : ℕ → I := fun n => Nat.rec ⟨e 0, hCI ⟨0, rfl⟩⟩ (fun n x => g x (n + 1)) n
  have ha (n : ℕ) : e n ≤ (a n).1 := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact hg' _ _
  refine ⟨⟨fun n => (a n).1, monotone_nat_of_le_succ fun n => hg _ _⟩, ?_⟩
  refine Ideal.ext (Set.ext fun x => OmegaChain.mem_toIdeal.trans ⟨?_, fun hx => ?_⟩)
  · rintro ⟨i, hi⟩
    exact I.lower hi (a i).2
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hcof x hx
    exact ⟨n, hn.trans (ha n)⟩

variable (P) in
/-- Definition 9.4.4: the `ω`-chain completion of `P`. -/
def OmegaIdl : Type u := Antisymmetrization (OmegaChain P) (· ≤ ·)

instance : PartialOrder (OmegaIdl P) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (OmegaChain P) (· ≤ ·)))

namespace OmegaIdl

/-- The class of an `ω`-chain. -/
def mk (a : OmegaChain P) : OmegaIdl P := toAntisymmetrization (· ≤ ·) a

theorem mk_le_mk {a b : OmegaChain P} : mk a ≤ mk b ↔ a ≤ b := Iff.rfl

theorem mk_surjective : Function.Surjective (mk : OmegaChain P → OmegaIdl P) :=
  Quotient.mk_surjective

/-- The copy of `P` in its `ω`-chain completion. -/
def of (x : P) : OmegaIdl P := mk ⟨fun _ => x, monotone_const⟩

/-- Proposition 9.4.5 (i), first part. -/
theorem of_le_of {x y : P} : of x ≤ of y ↔ x ≤ y :=
  mk_le_mk.trans ⟨fun h => let ⟨_, h⟩ := h 0; h, fun h _ => ⟨0, h⟩⟩

/-- The `ω`-chain completion as a part of the ideal completion. -/
noncomputable def toIdeal : OmegaIdl P ↪o Ideal P :=
  OrderEmbedding.ofMapLEIff (fun a => (mk_surjective a).choose.toIdeal) fun a b => by
    rw [OmegaChain.toIdeal_le_toIdeal, ← mk_le_mk, (mk_surjective a).choose_spec,
      (mk_surjective b).choose_spec]

theorem toIdeal_mk (a : OmegaChain P) : toIdeal (mk a) = a.toIdeal := by
  have h : mk (mk_surjective (mk a)).choose = mk a := (mk_surjective (mk a)).choose_spec
  exact le_antisymm (OmegaChain.toIdeal_le_toIdeal.2 (mk_le_mk.1 h.le))
    (OmegaChain.toIdeal_le_toIdeal.2 (mk_le_mk.1 h.ge))

/-- Proposition 9.4.5 (i), second part: every `ω`-chain in `ω-Idl(P)` has a join. -/
theorem exists_isLUB (c : OmegaChain (OmegaIdl P)) : ∃ x, IsLUB (Set.range c.1) x := by
  choose a ha using fun j => mk_surjective (c.1 j)
  have hd : DirectedOn (· ≤ ·) (toIdeal '' Set.range c.1) :=
    c.directedOn_range.image_of_monotone toIdeal.monotone
  have hne : (toIdeal '' Set.range c.1).Nonempty := ⟨_, _, ⟨0, rfl⟩, rfl⟩
  have hmem (j : ℕ) (x : P) : x ∈ toIdeal (c.1 j) ↔ ∃ i, x ≤ (a j).1 i := by
    rw [← ha j, toIdeal_mk, OmegaChain.mem_toIdeal]
  obtain ⟨b, hb⟩ := exists_omegaChain (I := directedUnion _ hne hd)
    (C := Set.range fun p : ℕ × ℕ => (a p.1).1 p.2) (Set.countable_range _) (by
      rintro _ ⟨⟨j, i⟩, rfl⟩
      exact mem_directedUnion.2 ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, (hmem j _).2 ⟨i, le_rfl⟩⟩) (by
      intro x hx
      obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, hx⟩ := mem_directedUnion.1 hx
      obtain ⟨i, hi⟩ := (hmem j x).1 hx
      exact ⟨_, ⟨(j, i), rfl⟩, hi⟩)
  have hlub := isLUB_directedUnion hne hd
  rw [← hb, ← toIdeal_mk] at hlub
  exact ⟨mk b, fun x hx => toIdeal.le_iff_le.1 (hlub.1 ⟨x, hx, rfl⟩), fun y hy =>
    toIdeal.le_iff_le.1 (hlub.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact toIdeal.monotone (hy hx)))⟩

/-- Proposition 9.4.5 (ii): if `P` is countable, the two completions agree. -/
noncomputable def idealIso [Countable P] : OmegaIdl P ≃o Ideal P :=
  RelIso.ofSurjective toIdeal fun I => by
    obtain ⟨a, ha⟩ := exists_omegaChain (I := I) (Set.to_countable (I : Set P)) subset_rfl
      fun x hx => ⟨x, hx, le_rfl⟩
    exact ⟨mk a, (toIdeal_mk a).trans ha⟩

end OmegaIdl

end OmegaChain

section OmegaAlgebraic

/-- An `ω`-algebraic dcpo: the ideal completion of a countable poset, that is, an algebraic dcpo
with countably many compact elements. -/
def IsOmegaAlgebraicDcpo (D : Type u) [Preorder D] : Prop :=
  IsAlgebraicDcpo D ∧ Countable (Compacts D)

theorem isOmegaAlgebraicDcpo_iff_exists {D : Type u} [PartialOrder D] :
    IsOmegaAlgebraicDcpo D ↔
      ∃ (P : Type u) (_ : PartialOrder P), Countable P ∧ Nonempty (D ≃o Ideal P) := by
  constructor
  · rintro ⟨hD, hc⟩
    exact ⟨Compacts D, inferInstance, hc, ⟨hD.idealIso⟩⟩
  · rintro ⟨P, _, _, ⟨e⟩⟩
    have hcomp (x : D) : e.symm '' compactsBelow (e x) = compactsBelow x := by
      ext k
      constructor
      · rintro ⟨I, ⟨hI, hIx⟩, rfl⟩
        exact ⟨hI.orderIso e.symm, e.symm_apply_le.2 hIx⟩
      · exact fun ⟨hk, hkx⟩ => ⟨e k, ⟨hk.orderIso e, e.monotone hkx⟩, e.symm_apply_apply k⟩
    have hP := isAlgebraicDcpo_ideal P
    refine ⟨⟨fun S hne hd => ?_, fun x => hcomp x ▸ (hP.nonempty _).image _,
      fun x => hcomp x ▸ (hP.directed _).image_of_monotone e.symm.monotone, fun x => ?_⟩, ?_⟩
    · obtain ⟨I, hI⟩ := hP.dcpo (e '' S) (hne.image _) (hd.image_of_monotone e.monotone)
      exact ⟨e.symm I, e.isLUB_image.1 hI⟩
    · rw [← hcomp x, e.symm.isLUB_image]
      exact hP.isLUB (e x)
    · refine Function.Injective.countable
        (f := fun k : Compacts D => (TopSystem.compactsIdealIsoPoset P).symm
          ⟨e k.1, k.2.orderIso e⟩) fun k l h => ?_
      simpa [Subtype.ext_iff] using h

variable {D : Type u}

/-- Proposition 9.4.5 (iii), first part: in an `ω`-algebraic dcpo every element is the join of an
`ω`-chain of compact elements. -/
theorem IsOmegaAlgebraicDcpo.exists_omegaChain [Preorder D] (hD : IsOmegaAlgebraicDcpo D) (x : D) :
    ∃ a : OmegaChain D, (∀ i, IsCompactElement (a.1 i)) ∧ IsLUB (Set.range a.1) x := by
  obtain ⟨hD, _⟩ := hD
  obtain ⟨a, ha⟩ := TopologyViaLogic.exists_omegaChain (I := hD.toIdeal x) (Set.to_countable _)
    subset_rfl fun k hk => ⟨k, hk, le_rfl⟩
  have hmem (k : Compacts D) : k.1 ≤ x ↔ ∃ i, k ≤ a.1 i := by
    rw [← hD.mem_toIdeal, ← ha, OmegaChain.mem_toIdeal]
  refine ⟨⟨fun i => (a.1 i).1, fun i j h => a.2 h⟩, fun i => (a.1 i).2, ?_, fun y hy => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hmem _).2 ⟨i, le_rfl⟩
  · refine (hD.isLUB x).2 fun k hk => ?_
    obtain ⟨i, hi⟩ := (hmem ⟨k, hk.1⟩).1 hk.2
    exact le_trans (show k ≤ (a.1 i).1 from hi) (hy ⟨i, rfl⟩)

/-- Proposition 9.4.5 (iii), second part: in an `ω`-algebraic dcpo, compactness can be tested on
`ω`-chains. -/
theorem IsOmegaAlgebraicDcpo.isCompactElement_iff [PartialOrder D] (hD : IsOmegaAlgebraicDcpo D)
    {x : D} : IsCompactElement x ↔
      ∀ (a : OmegaChain D) (y : D), IsLUB (Set.range a.1) y → x ≤ y → ∃ i, x ≤ a.1 i := by
  constructor
  · intro h a y hy hxy
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h (Set.range a.1) y ⟨_, 0, rfl⟩ a.directedOn_range hy hxy
    exact ⟨i, hi⟩
  · intro h
    obtain ⟨a, ha, hx⟩ := hD.exists_omegaChain x
    obtain ⟨i, hi⟩ := h a x hx le_rfl
    exact hi.antisymm (hx.1 ⟨i, rfl⟩) ▸ ha i

end OmegaAlgebraic

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}}

/-- The remark after Theorem 9.4.6: a spectral locale is second countable iff it has countably
many compact opens. -/
theorem IsSpectral.isSecondCountable_iff (hD : D.IsSpectral) :
    D.IsSecondCountable ↔ Countable (Compacts D.Ω) := by
  have := hD.coherent
  constructor
  · rintro ⟨B, hB, h⟩
    have := hB.to_subtype
    classical
    have hsub : {k : D.Ω | IsCompactElement k} ⊆
        Set.range fun T : Finset B => (T.image Subtype.val).sup id := by
      intro k hk
      obtain ⟨S, hS, hSk⟩ := h k
      obtain ⟨T, hT, hTk⟩ := hk.exists_finset_sup_eq hSk
      refine ⟨T.subtype (· ∈ B), ?_⟩
      change ((T.subtype (· ∈ B)).image Subtype.val).sup id = k
      rw [← hTk]
      congr 1
      ext a
      simpa using fun ha => hS (hT ha)
    exact ((Set.countable_range _).mono hsub).to_subtype
  · intro h
    exact ⟨{k | IsCompactElement k}, Set.countable_coe_iff.1 h, fun a =>
      ⟨compactsBelow a, fun k (hk : k ∈ compactsBelow a) => hk.1,
        IsCoherentFrame.sSup_compactsBelow a⟩⟩

/-- Theorem 9.4.6: a spectral algebraic locale is second countable iff its points form an
`ω`-algebraic dcpo. -/
theorem IsSpectralAlgebraic.isSecondCountable_iff (hD : D.IsSpectralAlgebraic) :
    D.IsSecondCountable ↔ IsOmegaAlgebraicDcpo D.pt := by
  constructor
  · intro h
    have := hD.toIsSpectral.isSecondCountable_iff.1 h
    have : Countable {p : D.Ω // IsCompletelyCoprime p} :=
      Function.Injective.countable (f := fun p => (⟨p.1, p.2.compact⟩ : Compacts D.Ω))
        fun _ _ h =>
          Subtype.ext (congrArg (fun k : Compacts D.Ω => k.1) h)
    refine ⟨hD.isAlgebraicDcpo_pt, Function.Injective.countable
      (f := fun x => OrderDual.ofDual (hD.compactPointEquiv.symm x)) fun x y h => ?_⟩
    exact hD.compactPointEquiv.symm.injective (congrArg OrderDual.toDual h)
  · rintro ⟨_, _⟩
    have : Countable {p : D.Ω // IsCompletelyCoprime p} :=
      Function.Injective.countable (f := fun p => hD.compactPointEquiv (OrderDual.toDual p))
        fun _ _ h => congrArg OrderDual.ofDual (hD.compactPointEquiv.injective h)
    exact ⟨{p | IsCompletelyCoprime p}, Set.countable_coe_iff.1 this, fun a =>
      ⟨{p | IsCompletelyCoprime p ∧ p ≤ a}, fun _ hp => hp.1, hD.sSup_coprimes a⟩⟩

end TopSystem

end TopologyViaLogic
