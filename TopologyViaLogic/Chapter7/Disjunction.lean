module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Bounds.Basic
public import TopologyViaLogic.Chapter7.Specialization

/-!
# Section 7.2: directed disjunctions of points
-/

@[expose] public section

open Order

universe u v u₁ v₁

namespace TopologyViaLogic

/-- Definition 7.2.1. For a preorder, a set is directed in the sense of the book iff it is
nonempty and directed in the sense of Mathlib. -/
theorem nonempty_and_directedOn_iff {X : Type u} [Preorder X] {S : Set X} :
    S.Nonempty ∧ DirectedOn (· ≤ ·) S ↔
      ∀ F : Finset X, ↑F ⊆ S → ∃ x ∈ S, ∀ y ∈ F, y ≤ x := by
  classical
  constructor
  · rintro ⟨hne, hd⟩ F
    induction F using Finset.induction_on with
    | empty => exact fun _ => hne.imp fun _ h => ⟨h, by simp⟩
    | insert a F _ ih =>
      intro hF
      rw [Finset.coe_insert, Set.insert_subset_iff] at hF
      obtain ⟨b, hb, hFb⟩ := ih hF.2
      obtain ⟨c, hc, hac, hbc⟩ := hd a hF.1 b hb
      refine ⟨c, hc, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hac, (hFb x hx).trans hbc]
  · refine fun h => ⟨(h ∅ (by simp)).imp fun _ h => h.1, fun a ha b hb => ?_⟩
    obtain ⟨c, hc, h⟩ := h {a, b} (by simp [Set.insert_subset_iff, ha, hb])
    exact ⟨c, hc, h a (by simp), h b (by simp)⟩

namespace TopSystem

/-- The points of a system, preordered by `⊑`. -/
abbrev specPreorder (D : TopSystem.{u, v}) : Preorder D.pt where
  le := D.Spec
  le_refl := .refl
  le_trans _ _ _ := .trans

/-- The points of a localic system, partially ordered by specialization. -/
abbrev IsLocalic.specPartialOrder {D : TopSystem.{u, v}} (hD : D.IsLocalic) :
    PartialOrder D.pt where
  __ := D.specPreorder
  le_antisymm _ _ h h' := (isLocalic_iff_bijective.1 hD).1
    (DFunLike.ext _ _ fun a => propext ⟨h a, h' a⟩)

/-- `x` is the disjunction of the points in `S`. -/
def IsDisjunction (D : TopSystem.{u, v}) (S : Set D.pt) (x : D.pt) : Prop :=
  ∀ a, D.sat x a ↔ ∃ y ∈ S, D.sat y a

/-- `x` is a join of `S`: a least upper bound with respect to `⊑`. -/
def IsJoin (D : TopSystem.{u, v}) (S : Set D.pt) (x : D.pt) : Prop :=
  @IsLUB D.pt D.specPreorder.toLE S x

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}} {S : Set D.pt} {x x' : D.pt}

theorem isJoin_iff : D.IsJoin S x ↔
    (∀ y ∈ S, D.Spec y x) ∧ ∀ z, (∀ y ∈ S, D.Spec y z) → D.Spec x z := Iff.rfl

/-- Proposition 7.2.2. Any disjunction of points is a join. -/
theorem IsDisjunction.isJoin (h : D.IsDisjunction S x) : D.IsJoin S x := by
  refine isJoin_iff.2 ⟨fun y hy a ha => (h a).2 ⟨y, hy, ha⟩, fun z hz a ha => ?_⟩
  obtain ⟨y, hy, hya⟩ := (h a).1 ha
  exact hz y hy a hya

/-- If a disjunction exists, then every join is a disjunction. -/
theorem IsJoin.isDisjunction (h : D.IsJoin S x) (h' : D.IsDisjunction S x') :
    D.IsDisjunction S x := fun a =>
  Iff.trans ⟨(isJoin_iff.1 h).2 x' (isJoin_iff.1 h'.isJoin).1 a,
    (isJoin_iff.1 h'.isJoin).2 x (isJoin_iff.1 h).1 a⟩ (h' a)

/-- Two incomparable points have no disjunction. -/
theorem not_isDisjunction_pair {y z : D.pt} (h : ¬ D.Spec y z) (h' : ¬ D.Spec z y) :
    ¬ D.IsDisjunction {y, z} x := by
  intro H
  simp only [Spec, not_forall] at h h'
  obtain ⟨a, hya, hza⟩ := h
  obtain ⟨b, hzb, hyb⟩ := h'
  obtain ⟨w, hw, hwab⟩ := (H (a ⊓ b)).1
    (sat_inf.2 ⟨(H a).2 ⟨y, by simp, hya⟩, (H b).2 ⟨z, by simp, hzb⟩⟩)
  rw [sat_inf] at hwab
  rcases hw with rfl | rfl
  exacts [hyb hwab.2, hza hwab.1]

/-- Theorem 7.2.3. In a locale, any directed set of points has a disjunction. -/
theorem IsLocalic.exists_isDisjunction (hD : D.IsLocalic) (hne : S.Nonempty)
    (hd : DirectedOn D.Spec S) : ∃ x, D.IsDisjunction S x := by
  let z : FrameHom D.Ω Prop :=
    { toFun := fun a => ∃ y ∈ S, D.sat y a
      map_top' := eq_true (hne.imp fun _ h => ⟨h, sat_top⟩)
      map_inf' := fun a b => propext <| by
        constructor
        · rintro ⟨y, hy, h⟩
          exact ⟨⟨y, hy, (sat_inf.1 h).1⟩, ⟨y, hy, (sat_inf.1 h).2⟩⟩
        · rintro ⟨⟨y, hy, ha⟩, ⟨y', hy', hb⟩⟩
          obtain ⟨w, hw, h, h'⟩ := hd y hy y' hy'
          exact ⟨w, hw, sat_inf.2 ⟨h a ha, h' b hb⟩⟩
      map_sSup' := fun T => propext <| by
        simp only [sat_sSup, sSup_image, iSup_Prop_eq, exists_prop]
        exact ⟨fun ⟨y, hy, a, ha, h⟩ => ⟨a, ha, y, hy, h⟩,
          fun ⟨a, ha, y, hy, h⟩ => ⟨y, hy, a, ha, h⟩⟩ }
  obtain ⟨x, hx⟩ := (isLocalic_iff_bijective.1 hD).2 z
  exact ⟨x, fun a => Iff.of_eq (DFunLike.congr_fun hx a)⟩

/-- In a locale, the directed joins are exactly the directed disjunctions. -/
theorem IsLocalic.isJoin_iff_isDisjunction (hD : D.IsLocalic) (hne : S.Nonempty)
    (hd : DirectedOn D.Spec S) : D.IsJoin S x ↔ D.IsDisjunction S x := by
  obtain ⟨x', hx'⟩ := hD.exists_isDisjunction hne hd
  exact ⟨fun h => h.isDisjunction hx', fun h => h.isJoin⟩

/-- Lemma 7.2.4. Continuous maps preserve disjunctions of points. -/
theorem IsDisjunction.image (h : D.IsDisjunction S x) (f : Hom D E) :
    E.IsDisjunction (f.pt '' S) (f.pt x) := fun b => by
  rw [← f.sat_iff, h, Set.exists_mem_image]
  simp only [f.sat_iff]

/-- Continuous maps are monotone for `⊑`. -/
theorem Hom.spec_pt (f : Hom D E) {x y : D.pt} (h : D.Spec x y) : E.Spec (f.pt x) (f.pt y) :=
  fun b hb => (f.sat_iff y b).1 (h _ ((f.sat_iff x b).2 hb))

section Counterexamples

/-- In the Alexandrov topology of a poset a disjunction belongs to the set. -/
theorem mem_of_isDisjunction_upperSet {X : Type u} [PartialOrder X] {S : Set X} {x : X}
    (h : (@ofSpace X (Topology.upperSet X)).IsDisjunction S x) : x ∈ S := by
  let _ : TopologicalSpace X := Topology.upperSet X
  obtain ⟨(y : X), hy, (hxy : x ≤ y)⟩ :=
    (h (⟨Set.Ici x, IsUpperSet.Ici x⟩ : TopologicalSpace.Opens X)).1 (le_refl x)
  have : y ≤ x := spec_upperSet_iff.1 ((isJoin_iff.1 h.isJoin).1 y hy)
  exact le_antisymm hxy this ▸ hy

theorem isJoin_upperSet_iff {X : Type u} [Preorder X] {S : Set X} {x : X} :
    (@ofSpace X (Topology.upperSet X)).IsJoin S x ↔ IsLUB S x := by
  refine (@isJoin_iff (@ofSpace X (Topology.upperSet X)) S x).trans ?_
  refine and_congr (forall₂_congr fun _ _ => spec_upperSet_iff) (forall_congr' fun z =>
    imp_congr (forall₂_congr fun _ _ => spec_upperSet_iff) spec_upperSet_iff)

/-- The poset of the first counterexample: `x` and `y` with their join on top. -/
inductive Vee | x | y | xy
  deriving DecidableEq

instance : PartialOrder Vee where
  le a b := a = b ∨ b = .xy
  le_refl _ := .inl rfl
  le_trans := by rintro _ _ _ (rfl | rfl) (rfl | rfl) <;> simp
  le_antisymm := by rintro _ _ (rfl | rfl) (h | h) <;> simp_all

/-- The first counterexample to the converse of Proposition 7.2.2. -/
theorem vee_isJoin_not_isDisjunction :
    (@ofSpace Vee (Topology.upperSet Vee)).IsJoin {Vee.x, Vee.y} Vee.xy ∧
      ¬ (@ofSpace Vee (Topology.upperSet Vee)).IsDisjunction {Vee.x, Vee.y} Vee.xy := by
  refine ⟨isJoin_upperSet_iff.2 ⟨?_, fun z hz => ?_⟩, fun h => ?_⟩
  · exact fun _ _ => .inr rfl
  · have hx : Vee.x ≤ z := hz (.inl rfl)
    have hy : Vee.y ≤ z := hz (.inr rfl)
    rcases hx with rfl | rfl
    · rcases hy with h | h <;> cases h
    · exact le_rfl
  · rcases mem_of_isDisjunction_upperSet h with h | h <;> cases h

/-- The second counterexample to the converse of Proposition 7.2.2: a directed join that is not
a disjunction. The points are the natural numbers and one element above them; the book's frame,
`ω + 3` without `ω` in the opposite order, is the frame of upper sets. -/
theorem nat_isJoin_not_isDisjunction :
    let D := @ofSpace (WithTop ℕ) (Topology.upperSet _)
    let S : Set (WithTop ℕ) := Set.range WithTop.some
    S.Nonempty ∧ DirectedOn D.Spec S ∧ D.IsJoin S (⊤ : WithTop ℕ) ∧
      ¬ D.IsDisjunction S (⊤ : WithTop ℕ) := by
  refine ⟨⟨_, 0, rfl⟩, ?_, isJoin_upperSet_iff.2 ⟨fun _ _ => le_top, fun z hz => ?_⟩, fun h => ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩, spec_upperSet_iff.2 (WithTop.coe_le_coe.2 (le_max_left m n)),
      spec_upperSet_iff.2 (WithTop.coe_le_coe.2 (le_max_right m n))⟩
  · induction z using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe n =>
      have := WithTop.coe_le_coe.1 (hz ⟨n + 1, rfl⟩)
      omega
  · obtain ⟨n, hn⟩ := mem_of_isDisjunction_upperSet h
    exact WithTop.coe_ne_top hn

end Counterexamples

end TopSystem

end TopologyViaLogic
