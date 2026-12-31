module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.Ideal
public import Mathlib.Order.ScottContinuity
public import TopologyViaLogic.Chapter7.Scott

/-!
# Section 9.1: algebraic posets

The ideal completion `Idl(P)` is Mathlib's `Order.Ideal P`, and the compact elements are given by
Mathlib's `IsCompactElement`, whose definition is the book's.
-/

@[expose] public section

open Order Order.Ideal

universe u v w

namespace TopologyViaLogic

section Dcpo

variable {P : Type u} {D : Type v}

/-- A dcpo: a poset in which every (non-empty) directed subset has a join. -/
def IsDcpo (D : Type v) [Preorder D] : Prop :=
  ∀ S : Set D, S.Nonempty → DirectedOn (· ≤ ·) S → ∃ x, IsLUB S x

theorem isDcpo_of_completeLattice [CompleteLattice D] : IsDcpo D :=
  fun S _ _ => ⟨sSup S, isLUB_sSup S⟩

theorem _root_.DirectedOn.image_of_monotone [Preorder P] [Preorder D] {f : P → D}
    (hf : Monotone f) {S : Set P} (hS : DirectedOn (· ≤ ·) S) : DirectedOn (· ≤ ·) (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hS x hx y hy
  exact ⟨f z, ⟨z, hz, rfl⟩, hf hxz, hf hyz⟩

/-- Compactness of `x`, in topological form: `↑x` is Scott open. -/
theorem isCompactElement_iff_isScottOpen [Preorder D] {x : D} :
    IsCompactElement x ↔ IsScottOpen (Set.Ici x) := by
  constructor
  · exact fun h => ⟨.Ici x, fun S hne hd u hu hxu => h S u hne hd hu hxu⟩
  · exact fun h S u hne hd hu hxu => h.inacc S hne hd u hu hxu

end Dcpo

section IdealCompletion

variable {P : Type u} [Preorder P] {D : Type v}

theorem principal_mono : Monotone (principal : P → Ideal P) := fun _ _ h =>
  principal_le_iff.2 (mem_principal.2 h)

/-- Proposition 9.1.2 (ii): `P` is embedded in its ideal completion. -/
theorem principal_le_principal_iff {x y : P} : principal x ≤ principal y ↔ x ≤ y :=
  principal_le_iff.trans mem_principal

/-- The union of a directed set of ideals. -/
def directedUnion (S : Set (Ideal P)) (hne : S.Nonempty) (hd : DirectedOn (· ≤ ·) S) : Ideal P :=
  IsIdeal.toIdeal (I := ⋃ I ∈ S, (I : Set P))
    { IsLowerSet := isLowerSet_iUnion₂ fun I _ => I.lower
      Nonempty := by
        obtain ⟨I, hI⟩ := hne
        obtain ⟨x, hx⟩ := I.nonempty
        exact ⟨x, Set.mem_biUnion hI hx⟩
      Directed := by
        intro x hx y hy
        simp only [Set.mem_iUnion, exists_prop] at hx hy ⊢
        obtain ⟨I, hI, hx⟩ := hx
        obtain ⟨J, hJ, hy⟩ := hy
        obtain ⟨K, hK, hIK, hJK⟩ := hd I hI J hJ
        obtain ⟨z, hz, h⟩ := K.directed x (hIK hx) y (hJK hy)
        exact ⟨z, ⟨K, hK, hz⟩, h⟩ }

theorem mem_directedUnion {S : Set (Ideal P)} {hne : S.Nonempty} {hd : DirectedOn (· ≤ ·) S}
    {x : P} : x ∈ directedUnion S hne hd ↔ ∃ I ∈ S, x ∈ I := by
  rw [directedUnion, mem_toIdeal]
  simp

theorem isLUB_directedUnion {S : Set (Ideal P)} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) : IsLUB S (directedUnion S hne hd) :=
  ⟨fun _ hI _ hx => mem_directedUnion.2 ⟨_, hI, hx⟩, fun _ hJ _ hx => by
    obtain ⟨I, hI, hx⟩ := mem_directedUnion.1 hx
    exact hJ hI hx⟩

/-- A directed join of ideals is the union. -/
theorem mem_iff_of_isLUB {S : Set (Ideal P)} (hne : S.Nonempty) (hd : DirectedOn (· ≤ ·) S)
    {I : Ideal P} (hI : IsLUB S I) {x : P} : x ∈ I ↔ ∃ J ∈ S, x ∈ J := by
  rw [hI.unique (isLUB_directedUnion hne hd), mem_directedUnion]

/-- Proposition 9.1.2 (i): `Idl(P)` is a dcpo. -/
theorem isDcpo_ideal : IsDcpo (Ideal P) := fun _ hne hd => ⟨_, isLUB_directedUnion hne hd⟩

/-- Every ideal is the directed join of the principal ideals of its elements. -/
theorem isLUB_principal_image (I : Ideal P) : IsLUB (principal '' (I : Set P)) I := by
  refine ⟨?_, fun J hJ x hx => principal_le_iff.1 (hJ ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact principal_le_iff.2 hx

theorem directedOn_principal_image (I : Ideal P) :
    DirectedOn (· ≤ ·) (principal '' (I : Set P)) := I.directed.image_of_monotone principal_mono

/-- Proposition 9.1.2 (iii): the compact elements of `Idl(P)` are precisely the `↓x`. -/
theorem isCompactElement_ideal_iff {I : Ideal P} :
    IsCompactElement I ↔ ∃ x, principal x = I := by
  constructor
  · intro h
    obtain ⟨_, ⟨x, hx, rfl⟩, hIx⟩ := h _ I (I.nonempty.image _) (directedOn_principal_image I)
      (isLUB_principal_image I) le_rfl
    exact ⟨x, le_antisymm (principal_le_iff.2 hx) hIx⟩
  · rintro ⟨x, rfl⟩ S I hne hd hI hx
    obtain ⟨J, hJ, hxJ⟩ := (mem_iff_of_isLUB hne hd hI).1 (principal_le_iff.1 hx)
    exact ⟨J, hJ, principal_le_iff.2 hxJ⟩

theorem isCompactElement_principal (x : P) : IsCompactElement (principal x) :=
  isCompactElement_ideal_iff.2 ⟨x, rfl⟩

end IdealCompletion

section Algebraic

variable {D : Type v}

/-- The compact elements below `x`. -/
def compactsBelow [Preorder D] (x : D) : Set D := {k | IsCompactElement k ∧ k ≤ x}

@[simp] theorem mem_compactsBelow [Preorder D] {x k : D} :
    k ∈ compactsBelow x ↔ IsCompactElement k ∧ k ≤ x := Iff.rfl

/-- Definition 9.1.3. An algebraic dcpo: every element is the directed join of the compact elements
below it. -/
structure IsAlgebraicDcpo (D : Type v) [Preorder D] : Prop where
  dcpo : IsDcpo D
  nonempty (x : D) : (compactsBelow x).Nonempty
  directed (x : D) : DirectedOn (· ≤ ·) (compactsBelow x)
  isLUB (x : D) : IsLUB (compactsBelow x) x

/-- Proposition 9.1.2 (iv): `Idl(P)` is algebraic. -/
theorem isAlgebraicDcpo_ideal (P : Type u) [Preorder P] : IsAlgebraicDcpo (Ideal P) := by
  have key : ∀ I : Ideal P, compactsBelow I = principal '' (I : Set P) := by
    intro I
    ext J
    rw [mem_compactsBelow, isCompactElement_ideal_iff]
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩
      exact ⟨x, principal_le_iff.1 h, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, principal_le_iff.2 hx⟩
  exact ⟨isDcpo_ideal, fun I => key I ▸ I.nonempty.image _,
    fun I => key I ▸ directedOn_principal_image I, fun I => key I ▸ isLUB_principal_image I⟩

/-- The poset `KD` of compact elements of `D`. -/
abbrev Compacts (D : Type v) [Preorder D] : Type v := {k : D // IsCompactElement k}

theorem IsAlgebraicDcpo.le_iff [Preorder D] (hD : IsAlgebraicDcpo D) {x y : D} :
    x ≤ y ↔ ∀ k, IsCompactElement k → k ≤ x → k ≤ y :=
  ⟨fun h _ _ hk => hk.trans h, fun h => (hD.isLUB x).2 fun _ hk => h _ hk.1 hk.2⟩

/-- The ideal of compact elements below `x`. -/
def IsAlgebraicDcpo.toIdeal [Preorder D] (hD : IsAlgebraicDcpo D) (x : D) :
    Ideal (Compacts D) :=
  IsIdeal.toIdeal (I := {k | k.1 ≤ x})
    { IsLowerSet := fun _ _ h h' => le_trans h h'
      Nonempty := by
        obtain ⟨k, hk, hkx⟩ := hD.nonempty x
        exact ⟨⟨k, hk⟩, hkx⟩
      Directed := fun k hk l hl => by
        obtain ⟨m, hm, h⟩ := hD.directed x k ⟨k.2, hk⟩ l ⟨l.2, hl⟩
        exact ⟨⟨m, hm.1⟩, hm.2, h⟩ }

theorem IsAlgebraicDcpo.mem_toIdeal [Preorder D] (hD : IsAlgebraicDcpo D) {x : D}
    {k : Compacts D} : k ∈ hD.toIdeal x ↔ k.1 ≤ x := Ideal.mem_toIdeal _

/-- Proposition 9.1.4: an algebraic dcpo is the ideal completion of its poset of compact
elements. -/
noncomputable def IsAlgebraicDcpo.idealIso [PartialOrder D] (hD : IsAlgebraicDcpo D) :
    D ≃o Ideal (Compacts D) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff hD.toIdeal fun x y => by
      rw [hD.le_iff]
      exact ⟨fun h k hk hkx => hD.mem_toIdeal.1 (h (hD.mem_toIdeal (k := ⟨k, hk⟩) |>.2 hkx)),
        fun h k hk => hD.mem_toIdeal.2 (h k.1 k.2 (hD.mem_toIdeal.1 hk))⟩)
    (fun I => by
      have hd : DirectedOn (· ≤ ·) (Subtype.val '' (I : Set (Compacts D))) :=
        I.directed.image_of_monotone (Subtype.val_monotone _)
      obtain ⟨x, hx⟩ := hD.dcpo _ (I.nonempty.image _) hd
      refine ⟨x, Ideal.ext (Set.ext fun k => hD.mem_toIdeal.trans ⟨fun hk => ?_, fun hk =>
        hx.1 ⟨k, hk, rfl⟩⟩)⟩
      obtain ⟨_, ⟨l, hl, rfl⟩, hkl⟩ := k.2 _ x (I.nonempty.image _) hd hx hk
      exact I.lower hkl hl)

end Algebraic

section Extension

variable {P : Type u} [Preorder P] {D : Type v}

/-- Proposition 9.1.2 (v): the extension of a monotone function to `Idl(P)`. -/
noncomputable def idealExtend [Preorder D] (hD : IsDcpo D) (f : P →o D) (I : Ideal P) : D :=
  (hD (f '' I) (I.nonempty.image f) (I.directed.image_of_monotone f.monotone)).choose

theorem isLUB_idealExtend [Preorder D] (hD : IsDcpo D) (f : P →o D) (I : Ideal P) :
    IsLUB (f '' I) (idealExtend hD f I) :=
  (hD (f '' I) (I.nonempty.image f) (I.directed.image_of_monotone f.monotone)).choose_spec

theorem idealExtend_principal [PartialOrder D] (hD : IsDcpo D) (f : P →o D) (x : P) :
    idealExtend hD f (principal x) = f x := by
  refine (isLUB_idealExtend hD f _).unique ⟨?_, fun y hy => hy ⟨x, mem_principal_self, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact f.monotone hy

theorem upperScottContinuous_idealExtend [Preorder D] (hD : IsDcpo D) (f : P →o D) :
    UpperScottContinuous (idealExtend hD f) := by
  intro S hne hd I hI
  constructor
  · rintro _ ⟨J, hJ, rfl⟩
    refine (isLUB_idealExtend hD f J).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (isLUB_idealExtend hD f I).1 ⟨x, hI.1 hJ hx, rfl⟩
  · intro y hy
    refine (isLUB_idealExtend hD f I).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨J, hJ, hxJ⟩ := (mem_iff_of_isLUB hne hd hI).1 hx
    exact ((isLUB_idealExtend hD f J).1 ⟨x, hxJ, rfl⟩).trans (hy ⟨J, hJ, rfl⟩)

/-- A Scott continuous function on `Idl(P)` is determined by its values on `P`. -/
theorem isLUB_of_upperScottContinuous [Preorder D] {g : Ideal P → D}
    (hg : UpperScottContinuous g) (I : Ideal P) :
    IsLUB ((fun x => g (principal x)) '' (I : Set P)) (g I) := by
  have := hg (I.nonempty.image _) (directedOn_principal_image I) (isLUB_principal_image I)
  rwa [Set.image_image] at this

/-- Proposition 9.1.2 (v). A monotone function from `P` to a dcpo has a unique extension to
`Idl(P)` that preserves directed joins. -/
theorem existsUnique_idealExtend [PartialOrder D] (hD : IsDcpo D) (f : P →o D) :
    ∃! g : Ideal P → D, UpperScottContinuous g ∧ ∀ x, g (principal x) = f x := by
  refine ⟨idealExtend hD f, ⟨upperScottContinuous_idealExtend hD f, idealExtend_principal hD f⟩,
    fun g ⟨hg, h⟩ => funext fun I => ?_⟩
  have := isLUB_of_upperScottContinuous hg I
  simp only [h] at this
  exact this.unique (isLUB_idealExtend hD f I)

end Extension

section Meets

variable {P : Type u} [SemilatticeInf P]

/-- The meet of two ideals is their intersection. -/
def interIdeal (I J : Ideal P) : Ideal P :=
  IsIdeal.toIdeal (I := (I : Set P) ∩ J)
    { IsLowerSet := I.lower.inter J.lower
      Nonempty := by
        obtain ⟨x, hx⟩ := I.nonempty
        obtain ⟨y, hy⟩ := J.nonempty
        exact ⟨x ⊓ y, I.lower inf_le_left hx, J.lower inf_le_right hy⟩
      Directed := by
        rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
        obtain ⟨a, ha, h1, h2⟩ := I.directed x hx y hy
        obtain ⟨b, hb, h3, h4⟩ := J.directed x hx' y hy'
        exact ⟨a ⊓ b, ⟨I.lower inf_le_left ha, J.lower inf_le_right hb⟩, le_inf h1 h3,
          le_inf h2 h4⟩ }

theorem mem_interIdeal {I J : Ideal P} {x : P} : x ∈ interIdeal I J ↔ x ∈ I ∧ x ∈ J :=
  mem_toIdeal _

/-- Theorem 9.1.5 (i), first part: if `P` has binary meets, so has `Idl(P)`. (The empty meet is
Mathlib's `OrderTop (Ideal P)`.) -/
theorem isGLB_interIdeal (I J : Ideal P) : IsGLB {I, J} (interIdeal I J) := by
  constructor
  · rintro K (rfl | rfl) x hx
    exacts [(mem_interIdeal.1 hx).1, (mem_interIdeal.1 hx).2]
  · intro K hK x hx
    exact mem_interIdeal.2 ⟨hK (by simp) hx, hK (by simp) hx⟩

/-- Theorem 9.1.5 (i), second part: binary meets distribute over directed joins. -/
theorem isLUB_interIdeal (I : Ideal P) {S : Set (Ideal P)} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) {J : Ideal P} (hJ : IsLUB S J) :
    IsLUB (interIdeal I '' S) (interIdeal I J) := by
  constructor
  · rintro _ ⟨K, hK, rfl⟩ x hx
    rw [mem_interIdeal] at hx ⊢
    exact ⟨hx.1, hJ.1 hK hx.2⟩
  · intro K hK x hx
    obtain ⟨hxI, hxJ⟩ := mem_interIdeal.1 hx
    obtain ⟨L, hL, hxL⟩ := (mem_iff_of_isLUB hne hd hJ).1 hxJ
    exact hK ⟨L, hL, rfl⟩ (mem_interIdeal.2 ⟨hxI, hxL⟩)

/-- Theorem 9.1.5 (iv) for binary meets: `x ↦ ↓x` preserves them. -/
theorem principal_inf (x y : P) :
    (principal (x ⊓ y) : Ideal P) = interIdeal (principal x) (principal y) :=
  Ideal.ext (Set.ext fun _ => mem_principal.trans (le_inf_iff.trans
    (mem_interIdeal.trans (and_congr mem_principal mem_principal)).symm))

/-- Theorem 9.1.5 (iv) for binary meets: if meets distribute over directed joins in `D`, the
extension of a function preserving binary meets preserves them. -/
theorem idealExtend_interIdeal {D : Type v} [SemilatticeInf D] (hD : IsDcpo D)
    (hdist : ∀ (a : D) (S : Set D), S.Nonempty → DirectedOn (· ≤ ·) S → ∀ x, IsLUB S x →
      IsLUB ((a ⊓ ·) '' S) (a ⊓ x))
    (f : P →o D) (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (I J : Ideal P) :
    idealExtend hD f (interIdeal I J) = idealExtend hD f I ⊓ idealExtend hD f J := by
  have hI := isLUB_idealExtend hD f I
  have hJ := isLUB_idealExtend hD f J
  have hIJ := isLUB_idealExtend hD f (interIdeal I J)
  have dir (K : Ideal P) := K.directed.image_of_monotone f.monotone
  apply le_antisymm
  · refine hIJ.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, h'⟩ := mem_interIdeal.1 hx
    exact le_inf (hI.1 ⟨x, h, rfl⟩) (hJ.1 ⟨x, h', rfl⟩)
  · refine (hdist _ _ (J.nonempty.image f) (dir J) _ hJ).2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change _ ⊓ _ ≤ _
    rw [inf_comm]
    refine (hdist _ _ (I.nonempty.image f) (dir I) _ hI).2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change f y ⊓ f x ≤ _
    rw [← hf]
    exact hIJ.1 ⟨_, mem_interIdeal.2 ⟨I.lower inf_le_right hx, J.lower inf_le_left hy⟩, rfl⟩

end Meets

section Joins

variable {P : Type u} [SemilatticeSup P] [OrderBot P]

/-- Theorem 9.1.5 (ii): if `P` has finite joins then `Idl(P)` has all joins. (That `Idl(P)` is a
complete lattice is Mathlib's instance.) -/
theorem mem_sSup_ideal {S : Set (Ideal P)} {x : P} :
    x ∈ sSup S ↔ ∃ T : Finset P, (∀ a ∈ T, ∃ I ∈ S, a ∈ I) ∧ x ≤ T.sup id := by
  classical
  constructor
  · let J : Ideal P := IsIdeal.toIdeal
      (I := {x | ∃ T : Finset P, (∀ a ∈ T, ∃ I ∈ S, a ∈ I) ∧ x ≤ T.sup id})
      { IsLowerSet := fun _ _ h ⟨T, hT, h'⟩ => ⟨T, hT, h.trans h'⟩
        Nonempty := ⟨⊥, ∅, by simp, bot_le⟩
        Directed := by
          rintro x ⟨T, hT, hx⟩ y ⟨U, hU, hy⟩
          refine ⟨T.sup id ⊔ U.sup id, ⟨T ∪ U, fun a ha => ?_, by rw [Finset.sup_union]⟩,
            le_sup_of_le_left hx, le_sup_of_le_right hy⟩
          exact (Finset.mem_union.1 ha).elim (hT a) (hU a) }
    have h : sSup S ≤ J := sSup_le fun I hI y hy =>
      (mem_toIdeal _).2 ⟨{y}, by simpa using ⟨I, hI, hy⟩, by simp⟩
    exact fun hx => (mem_toIdeal _).1 (h hx)
  · rintro ⟨T, hT, hx⟩
    refine (sSup S).lower hx ((finsetSup_mem_iff _).2 fun a ha => ?_)
    obtain ⟨I, hI, haI⟩ := hT a ha
    exact le_sSup hI haI

/-- Theorem 9.1.5 (iv) for finite joins: `x ↦ ↓x` preserves them. -/
theorem principal_sup (x y : P) : (principal (x ⊔ y) : Ideal P) = principal x ⊔ principal y := by
  apply le_antisymm
  · exact principal_le_iff.2 (sup_mem (le_sup_left (a := principal x) mem_principal_self)
      (le_sup_right (b := principal y) mem_principal_self))
  · exact sup_le (principal_mono le_sup_left) (principal_mono le_sup_right)

omit [OrderBot P] in
theorem idealExtend_eq_sSup {D : Type v} [CompleteLattice D] (f : P →o D) (I : Ideal P) :
    idealExtend isDcpo_of_completeLattice f I = sSup (f '' I) :=
  (isLUB_idealExtend _ f I).unique (isLUB_sSup _)

/-- Theorem 9.1.5 (iv) for joins: the extension of a function preserving finite joins preserves
all joins. -/
theorem sSup_image_sSup {D : Type v} [CompleteLattice D] (f : SupBotHom P D)
    (S : Set (Ideal P)) :
    sSup (f '' (sSup S : Ideal P)) = sSup ((fun I : Ideal P => sSup (f '' (I : Set P))) '' S) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨T, hT, hxT⟩ := mem_sSup_ideal.1 hx
    refine (OrderHomClass.mono f hxT).trans ?_
    rw [map_finset_sup]
    refine Finset.sup_le fun a ha => ?_
    obtain ⟨I, hI, haI⟩ := hT a ha
    exact (le_sSup ⟨a, haI, rfl⟩ : f a ≤ sSup (f '' (I : Set P))).trans (le_sSup ⟨I, hI, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨I, hI, rfl⟩
    exact sSup_le_sSup (Set.image_mono (le_sSup hI : I ≤ sSup S))

end Joins

section Distrib

variable {K : Type u} [DistribLattice K] [BoundedOrder K]

/-- Theorem 9.1.5 (iii): if `K` is a distributive lattice then `Idl(K)` is a frame. -/
instance : Order.Frame (Ideal K) :=
  have key (I : Ideal K) (S : Set (Ideal K)) : I ⊓ sSup S ≤ ⨆ J ∈ S, I ⊓ J := fun x hx => by
    obtain ⟨hxI, hxS⟩ := mem_inf.1 hx
    obtain ⟨T, hT, hxT⟩ := mem_sSup_ideal.1 hxS
    have h : x = T.sup fun a => x ⊓ a := by
      rw [← Finset.sup_inf_distrib_left]
      exact (inf_eq_left.2 hxT).symm
    rw [h]
    refine (finsetSup_mem_iff _).2 fun a ha => ?_
    obtain ⟨J, hJ, haJ⟩ := hT a ha
    exact le_iSup₂ (f := fun J (_ : J ∈ S) => I ⊓ J) J hJ
      (mem_inf.2 ⟨I.lower inf_le_left hxI, J.lower inf_le_right haJ⟩)
  { (inferInstance : CompleteLattice (Ideal K)) with
    himp := fun I J => sSup {L | L ⊓ I ≤ J}
    compl := fun I => sSup {L | L ⊓ I ≤ ⊥}
    himp_bot := fun _ => rfl
    le_himp_iff := fun L I J => by
      refine ⟨fun h => ?_, fun h => le_sSup h⟩
      refine (inf_le_inf_right I h).trans ?_
      rw [inf_comm]
      refine (key _ _).trans (iSup₂_le fun M hM => ?_)
      rw [inf_comm]
      exact hM }

/-- Theorem 9.1.5 (iv): `x ↦ ↓x` as a homomorphism of distributive lattices. -/
def principalHom (K : Type u) [DistribLattice K] [BoundedOrder K] :
    BoundedLatticeHom K (Ideal K) where
  toFun := principal
  map_sup' := principal_sup
  map_inf' _ _ := Ideal.ext (Set.ext fun _ => mem_principal.trans (le_inf_iff.trans
    (mem_inf.trans (and_congr mem_principal mem_principal)).symm))
  map_top' := principal_top
  map_bot' := principal_bot

@[simp] theorem principalHom_apply (x : K) : principalHom K x = principal x := rfl

variable {A : Type v} [Order.Frame A]

/-- Theorem 9.1.5 (iv): a homomorphism of distributive lattices from `K` to a frame extends to a
frame homomorphism on `Idl(K)`. -/
def idealLift (f : BoundedLatticeHom K A) : FrameHom (Ideal K) A where
  toFun I := sSup (f '' I)
  map_inf' I J := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_inf (le_sSup ⟨x, (mem_inf.1 hx).1, rfl⟩) (le_sSup ⟨x, (mem_inf.1 hx).2, rfl⟩)
    · rw [sSup_inf_sSup]
      refine iSup₂_le ?_
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      change f x ⊓ f y ≤ _
      rw [← map_inf]
      exact le_sSup ⟨_, mem_inf.2 ⟨I.lower inf_le_left hx, J.lower inf_le_right hy⟩, rfl⟩
  map_top' := top_le_iff.1 (le_sSup ⟨⊤, trivial, map_top f⟩)
  map_sSup' S := sSup_image_sSup f.toSupBotHom S

theorem idealLift_apply (f : BoundedLatticeHom K A) (I : Ideal K) :
    idealLift f I = sSup (f '' I) := rfl

@[simp] theorem idealLift_principal (f : BoundedLatticeHom K A) (x : K) :
    idealLift f (principal x) = f x := by
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨x, mem_principal_self, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact OrderHomClass.mono f hy

theorem ideal_eq_sSup (I : Ideal K) : I = sSup (principal '' (I : Set K)) :=
  (isLUB_principal_image I).unique (isLUB_sSup _)

/-- Frame homomorphisms on `Idl(K)` are determined by their values on `K`. -/
theorem idealHom_ext {f g : FrameHom (Ideal K) A} (h : ∀ x, f (principal x) = g (principal x)) :
    f = g := by
  ext I
  rw [ideal_eq_sSup I, map_sSup, map_sSup, Set.image_image, Set.image_image]
  simp only [h]

/-- Theorem 9.1.5 (iv) as a bijection: `Idl(K)` is the free frame over the distributive
lattice `K`. -/
def idealHomEquiv (K : Type u) [DistribLattice K] [BoundedOrder K] (A : Type v)
    [Order.Frame A] : BoundedLatticeHom K A ≃ FrameHom (Ideal K) A where
  toFun := idealLift
  invFun g :=
    { toFun := fun x => g (principal x)
      map_sup' := fun x y => by rw [principal_sup, map_sup]
      map_inf' := fun x y => by
        rw [← principalHom_apply, map_inf, map_inf, principalHom_apply, principalHom_apply]
      map_top' := by rw [principal_top, map_top]
      map_bot' := by rw [principal_bot, map_bot] }
  left_inv f := by ext x; exact idealLift_principal f x
  right_inv g := idealHom_ext fun x => idealLift_principal _ x

end Distrib

section FiniteJoins

variable {D : Type v} [SemilatticeSup D] [OrderBot D]

/-- Proposition 9.1.6, for posets with all finite joins: finite joins of compact elements are
compact. (The binary case is Mathlib's `IsCompactElement.sup`.) The proposition of the book, about
those finite joins that exist in an arbitrary poset, is `isCompactElement_of_isLUB` in
Chapter 10. -/
theorem isCompactElement_finsetSup {ι : Type*} (T : Finset ι) (f : ι → D)
    (h : ∀ i ∈ T, IsCompactElement (f i)) : IsCompactElement (T.sup f) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T _ ih =>
    rw [Finset.sup_insert]
    exact (h i (by simp)).sup (ih fun j hj => h j (by simp [hj]))

/-- In a complete lattice, algebraicity needs no directedness: it is Mathlib's
`IsCompactlyGenerated`. -/
theorem isAlgebraicDcpo_iff {A : Type v} [CompleteLattice A] :
    IsAlgebraicDcpo A ↔ ∀ a : A, sSup (compactsBelow a) = a := by
  refine ⟨fun h a => ((h.isLUB a).unique (isLUB_sSup _)).symm, fun h =>
    ⟨isDcpo_of_completeLattice, fun a => ⟨⊥, .bot, bot_le⟩, fun a k hk l hl =>
      ⟨k ⊔ l, ⟨hk.1.sup hl.1, sup_le hk.2 hl.2⟩, le_sup_left, le_sup_right⟩, fun a => ?_⟩⟩
  have := isLUB_sSup (compactsBelow a)
  rwa [h a] at this

end FiniteJoins

end TopologyViaLogic
