module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.UpperLower.Closure
public import TopologyViaLogic.Chapter10.MubClosure

/-!
# Section 11.1: non-determinism and sets

The upper (Smyth), lower (Hoare) and Egli-Milner preorders on sets, Proposition 11.1.1, and the
corresponding preorders on finite sets, whose ideal completions describe the points of the three
power domains.
-/

@[expose] public section

open Order

universe u v w

namespace TopologyViaLogic

section Sets

variable {X : Type u} [Preorder X] {A B C : Set X}

/-- The upper, or Smyth, preorder: every element of `B` refines an element of `A`. -/
def UpperLE (A B : Set X) : Prop := ∀ y ∈ B, ∃ x ∈ A, x ≤ y

/-- The lower, or Hoare, preorder: every element of `A` is refined by an element of `B`. -/
def LowerLE (A B : Set X) : Prop := ∀ x ∈ A, ∃ y ∈ B, x ≤ y

/-- The Egli-Milner preorder: the elements of the set are refined. -/
def EgliMilnerLE (A B : Set X) : Prop := (∀ x ∈ A, ∃ y ∈ B, x ≤ y) ∧ ∀ y ∈ B, ∃ x ∈ A, x ≤ y

/-- Proposition 11.1.1 (i). -/
theorem upperLE_iff : UpperLE A B ↔ (upperClosure B : Set X) ⊆ upperClosure A := by
  constructor
  · rintro h z ⟨y, hy, hyz⟩
    obtain ⟨x, hx, hxy⟩ := h y hy
    exact ⟨x, hx, hxy.trans hyz⟩
  · exact fun h y hy => h (subset_upperClosure hy)

/-- Proposition 11.1.1 (ii). -/
theorem lowerLE_iff : LowerLE A B ↔ (lowerClosure A : Set X) ⊆ lowerClosure B := by
  constructor
  · rintro h z ⟨x, hx, hzx⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact ⟨y, hy, hzx.trans hxy⟩
  · exact fun h x hx => h (subset_lowerClosure hx)

/-- Proposition 11.1.1 (iii). -/
theorem egliMilnerLE_iff : EgliMilnerLE A B ↔ UpperLE A B ∧ LowerLE A B := and_comm

theorem UpperLE.refl (A : Set X) : UpperLE A A := fun x hx => ⟨x, hx, le_rfl⟩

theorem UpperLE.trans (h : UpperLE A B) (h' : UpperLE B C) : UpperLE A C := fun z hz =>
  let ⟨y, hy, hyz⟩ := h' z hz
  let ⟨x, hx, hxy⟩ := h y hy
  ⟨x, hx, hxy.trans hyz⟩

theorem LowerLE.refl (A : Set X) : LowerLE A A := fun x hx => ⟨x, hx, le_rfl⟩

theorem LowerLE.trans (h : LowerLE A B) (h' : LowerLE B C) : LowerLE A C := fun x hx =>
  let ⟨y, hy, hxy⟩ := h x hx
  let ⟨z, hz, hyz⟩ := h' y hy
  ⟨z, hz, hxy.trans hyz⟩

/-- Refining the elements of a set refines the set. -/
theorem egliMilnerLE_image {ι : Type v} {f g : ι → X} (h : ∀ i, f i ≤ g i) (S : Set ι) :
    EgliMilnerLE (f '' S) (g '' S) := by
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨g i, ⟨i, hi, rfl⟩, h i⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨f i, ⟨i, hi, rfl⟩, h i⟩

/-- Demonic non-determinism: a set is refined by dropping elements and by refining the remaining
ones. -/
theorem upperLE_iff_exists_subset : UpperLE A B ↔ ∃ A' ⊆ A, EgliMilnerLE A' B :=
  ⟨fun h => ⟨{x ∈ A | ∃ y ∈ B, x ≤ y}, Set.sep_subset _ _, fun _ hx => hx.2, fun y hy =>
      let ⟨x, hx, hxy⟩ := h y hy
      ⟨x, ⟨hx, y, hy, hxy⟩, hxy⟩⟩,
    fun ⟨_, hA, h⟩ y hy => let ⟨x, hx, hxy⟩ := h.2 y hy; ⟨x, hA hx, hxy⟩⟩

/-- Angelic non-determinism: a set is refined by refining its elements and adding new ones. -/
theorem lowerLE_iff_exists_subset : LowerLE A B ↔ ∃ B' ⊆ B, EgliMilnerLE A B' :=
  ⟨fun h => ⟨{y ∈ B | ∃ x ∈ A, x ≤ y}, Set.sep_subset _ _, fun x hx =>
      let ⟨y, hy, hxy⟩ := h x hx
      ⟨y, ⟨hy, x, hx, hxy⟩, hxy⟩, fun _ hy => hy.2⟩,
    fun ⟨_, hB, h⟩ x hx => let ⟨y, hy, hxy⟩ := h.1 x hx; ⟨y, hB hy, hxy⟩⟩

end Sets

section FiniteSets

/-- The finite subsets of `X`, preordered by the upper preorder. -/
structure UpperFin (X : Type u) where
  /-- The underlying finite set. -/
  set : Finset X

/-- The finite subsets of `X`, preordered by the lower preorder. -/
structure LowerFin (X : Type u) where
  /-- The underlying finite set. -/
  set : Finset X

/-- The finite subsets of `X`, preordered by the Egli-Milner preorder. -/
structure EgliMilnerFin (X : Type u) where
  /-- The underlying finite set. -/
  set : Finset X

variable {X : Type u} [Preorder X]

instance : Preorder (UpperFin X) where
  le F G := UpperLE (F.set : Set X) G.set
  le_refl F := .refl _
  le_trans _ _ _ h h' := h.trans h'

instance : Preorder (LowerFin X) where
  le F G := LowerLE (F.set : Set X) G.set
  le_refl F := .refl _
  le_trans _ _ _ h h' := h.trans h'

instance : Preorder (EgliMilnerFin X) where
  le F G := EgliMilnerLE (F.set : Set X) G.set
  le_refl F := egliMilnerLE_iff.2 ⟨.refl _, .refl _⟩
  le_trans _ _ _ h h' := egliMilnerLE_iff.2
    ⟨(egliMilnerLE_iff.1 h).1.trans (egliMilnerLE_iff.1 h').1,
      (egliMilnerLE_iff.1 h).2.trans (egliMilnerLE_iff.1 h').2⟩

theorem UpperFin.le_iff {F G : UpperFin X} : F ≤ G ↔ ∀ y ∈ G.set, ∃ x ∈ F.set, x ≤ y := Iff.rfl

theorem LowerFin.le_iff {F G : LowerFin X} : F ≤ G ↔ ∀ x ∈ F.set, ∃ y ∈ G.set, x ≤ y := Iff.rfl

theorem EgliMilnerFin.le_iff {F G : EgliMilnerFin X} : F ≤ G ↔
    (∀ x ∈ F.set, ∃ y ∈ G.set, x ≤ y) ∧ ∀ y ∈ G.set, ∃ x ∈ F.set, x ≤ y := Iff.rfl

end FiniteSets

section Completion

variable {P : Type u} [Preorder P] {X : Type v} [PartialOrder X]

/-- If the compact elements of an algebraic dcpo `X` are represented by the elements of a preordered
set `P`, then the quotient of `P` by the equivalence relation of its preorder is isomorphic to the
poset of compact elements. -/
noncomputable def quotientIsoCompacts (f : P → X) (hf : ∀ p q, f p ≤ f q ↔ p ≤ q)
    (hc : ∀ x, IsCompactElement x ↔ ∃ p, f p = x) :
    Antisymmetrization P (· ≤ ·) ≃o Compacts X :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (Quotient.lift (fun p => (⟨f p, (hc _).2 ⟨p, rfl⟩⟩ : Compacts X)) fun p q h =>
      Subtype.ext (((hf p q).2 h.1).antisymm ((hf q p).2 h.2))) (by
        rintro ⟨p⟩ ⟨q⟩
        exact hf p q)) fun ⟨x, hx⟩ => by
      obtain ⟨p, rfl⟩ := (hc x).1 hx
      exact ⟨toAntisymmetrization _ p, rfl⟩

@[simp] theorem quotientIsoCompacts_apply {f : P → X} {hf : ∀ p q, f p ≤ f q ↔ p ≤ q}
    {hc : ∀ x, IsCompactElement x ↔ ∃ p, f p = x} (p : P) :
    (quotientIsoCompacts f hf hc (toAntisymmetrization _ p)).1 = f p := rfl

/-- In the same situation `X` is isomorphic to the ideal completion of `P`. (It makes no difference
whether the ideals are taken in `P` or in its quotient.) -/
noncomputable def idealIsoOfCompacts (hX : IsAlgebraicDcpo X) (f : P → X)
    (hf : ∀ p q, f p ≤ f q ↔ p ≤ q) (hc : ∀ x, IsCompactElement x ↔ ∃ p, f p = x) :
    X ≃o Ideal P :=
  have hdir (x : X) : DirectedOn (· ≤ ·) {p | f p ≤ x} := fun p hp q hq => by
    obtain ⟨k, hk, h1, h2⟩ := hX.directed x (f p) ⟨(hc _).2 ⟨p, rfl⟩, hp⟩ (f q)
      ⟨(hc _).2 ⟨q, rfl⟩, hq⟩
    obtain ⟨r, rfl⟩ := (hc k).1 hk.1
    exact ⟨r, hk.2, (hf _ _).1 h1, (hf _ _).1 h2⟩
  let g (x : X) : Ideal P := IsIdeal.toIdeal (I := {p | f p ≤ x})
    { IsLowerSet := fun _ _ h h' => ((hf _ _).2 h).trans h'
      Nonempty := by
        obtain ⟨k, hk⟩ := hX.nonempty x
        obtain ⟨p, rfl⟩ := (hc k).1 hk.1
        exact ⟨p, hk.2⟩
      Directed := hdir x }
  have hg (x : X) (p : P) : p ∈ g x ↔ f p ≤ x := Ideal.mem_toIdeal _
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff g fun x y => by
      rw [hX.le_iff]
      refine ⟨fun h k hk hkx => ?_, fun h p hp => (hg y p).2 (h _ ((hc _).2 ⟨p, rfl⟩) ?_)⟩
      · obtain ⟨p, rfl⟩ := (hc k).1 hk
        exact (hg y p).1 (h ((hg x p).2 hkx))
      · exact (hg x p).1 hp) fun I => by
    have hmono : Monotone f := fun p q h => (hf p q).2 h
    have hd := I.directed.image_of_monotone hmono
    obtain ⟨x, hx⟩ := hX.dcpo (f '' I) (I.nonempty.image f) hd
    refine ⟨x, Ideal.ext (Set.ext fun p => (hg x p).trans ⟨fun hp => ?_, fun hp => ?_⟩)⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ :=
        (hc (f p)).2 ⟨p, rfl⟩ _ x (I.nonempty.image f) hd hx hp
      exact I.lower ((hf _ _).1 hpq) hq
    · exact hx.1 ⟨p, hp, rfl⟩

theorem mem_idealIsoOfCompacts {hX : IsAlgebraicDcpo X} {f : P → X}
    {hf : ∀ p q, f p ≤ f q ↔ p ≤ q} {hc : ∀ x, IsCompactElement x ↔ ∃ p, f p = x} {x : X} {p : P} :
    p ∈ idealIsoOfCompacts hX f hf hc x ↔ f p ≤ x := Iff.rfl

end Completion

section UpperLattice

/-! ### The lattice operations of Proposition 11.2.4

They are described in the preordered set of finite sets, so that they are determined only up to
equivalence. -/

namespace UpperFin

variable {X : Type u} [Preorder X] [DecidableEq X]

omit [DecidableEq X] in
/-- The empty set is the greatest element. -/
theorem isTop_empty : IsTop (⟨∅⟩ : UpperFin X) := fun F => by
  rw [le_iff]
  simp

/-- Unions are meets. -/
theorem isGLB_union (F G : Finset X) :
    IsGLB {(⟨F⟩ : UpperFin X), ⟨G⟩} (⟨F ∪ G⟩ : UpperFin X) := by
  constructor
  · rintro _ (rfl | rfl)
    · exact fun x hx => ⟨x, Finset.mem_union_left _ hx, le_rfl⟩
    · exact fun x hx => ⟨x, Finset.mem_union_right _ hx, le_rfl⟩
  · intro H hH
    have h1 : H ≤ ⟨F⟩ := hH (by simp)
    have h2 : H ≤ ⟨G⟩ := hH (by simp)
    exact fun x hx => (Finset.mem_union.1 hx).elim (h1 x) (h2 x)

end UpperFin

variable {X : Type u} [PartialOrder X]

/-- The minimal upper bounds of a finite set of compact elements, as a finite set. -/
theorem IsCoherentAlgebraic.exists_finset_mub (hX : IsCoherentAlgebraic X)
    (T : Finset (Compacts X)) : ∃ M : Finset (Compacts X),
      (∀ k, k ∈ M ↔ IsMub (Subtype.val '' (T : Set (Compacts X))) k.1) ∧
      ∀ u : X, (∀ t ∈ T, t.1 ≤ u) → ∃ m ∈ M, m.1 ≤ u := by
  classical
  have hf : (Subtype.val '' (T : Set (Compacts X))).Finite := T.finite_toSet.image _
  have hc : ∀ t ∈ Subtype.val '' (T : Set (Compacts X)), IsCompactElement t := by
    rintro _ ⟨t, _, rfl⟩
    exact t.2
  obtain ⟨h1, h2⟩ := finite_mub hX hf hc
  have hf' : {k : Compacts X | IsMub (Subtype.val '' (T : Set (Compacts X))) k.1}.Finite :=
    h1.preimage Subtype.val_injective.injOn
  refine ⟨hf'.toFinset, fun k => hf'.mem_toFinset, fun u hu => ?_⟩
  obtain ⟨x, hxu, hx⟩ := h2 u (by
    rintro _ ⟨t, ht, rfl⟩
    exact hu t ht)
  exact ⟨⟨x, hx.isCompactElement hX hf hc⟩, hf'.mem_toFinset.2 hx, hxu⟩

/-- Proposition 11.2.4: the finite set of minimal points is the least element. -/
theorem UpperFin.exists_isBot (hX : IsCoherentAlgebraic X) : ∃ M : Finset (Compacts X),
    (∀ k, k ∈ M ↔ IsMin k.1) ∧ IsBot (⟨M⟩ : UpperFin (Compacts X)) := by
  obtain ⟨M, h1, h2⟩ := hX.exists_finset_mub ∅
  refine ⟨M, fun k => (h1 k).trans ?_, fun F y _ => h2 y.1 (by simp)⟩
  simp [IsMub, Minimal, IsMin]

/-- Proposition 11.2.4: joins are given by the minimal upper bounds of pairs. -/
theorem UpperFin.exists_isLUB (hX : IsCoherentAlgebraic X) (F G : Finset (Compacts X)) :
    ∃ M : Finset (Compacts X), (∀ k, k ∈ M ↔ ∃ x ∈ F, ∃ y ∈ G, IsMub {x.1, y.1} k.1) ∧
      IsLUB {(⟨F⟩ : UpperFin (Compacts X)), ⟨G⟩} ⟨M⟩ := by
  classical
  choose μ h1 h2 using fun p : Compacts X × Compacts X => hX.exists_finset_mub {p.1, p.2}
  have hμ (k) : k ∈ (F ×ˢ G).biUnion μ ↔ ∃ x ∈ F, ∃ y ∈ G, IsMub {x.1, y.1} k.1 := by
    simp only [Finset.mem_biUnion, Finset.mem_product, Prod.exists, h1, Finset.coe_insert,
      Finset.coe_singleton, Set.image_pair]
    exact ⟨fun ⟨x, y, h, h'⟩ => ⟨x, h.1, y, h.2, h'⟩,
      fun ⟨x, h, y, h', h''⟩ => ⟨x, y, ⟨h, h'⟩, h''⟩⟩
  refine ⟨(F ×ˢ G).biUnion μ, hμ, ?_, fun H hH => ?_⟩
  · rintro _ (rfl | rfl) k hk
    · obtain ⟨x, hx, y, _, h⟩ := (hμ k).1 hk
      exact ⟨x, hx, h.1 (by simp)⟩
    · obtain ⟨x, _, y, hy, h⟩ := (hμ k).1 hk
      exact ⟨y, hy, h.1 (by simp)⟩
  · have hF : (⟨F⟩ : UpperFin (Compacts X)) ≤ H := hH (by simp)
    have hG : (⟨G⟩ : UpperFin (Compacts X)) ≤ H := hH (by simp)
    intro z hz
    obtain ⟨x, hx, hxz⟩ := hF z hz
    obtain ⟨y, hy, hyz⟩ := hG z hz
    obtain ⟨m, hm, hmz⟩ := h2 (x, y) z.1 (by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hxz
      · rw [Finset.mem_singleton.1 ht]
        exact hyz)
    exact ⟨m, Finset.mem_biUnion.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, hm⟩, hmz⟩

end UpperLattice

end TopologyViaLogic
