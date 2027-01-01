module

public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.Compact
public import TopologyViaLogic.Chapter7.Specialization
public import TopologyViaLogic.Chapter8.HofmannMislove

/-!
# Section 8.3: compactness and the reals

These are standard theorems. We state them for the book's notion of compactness and take the
proofs from Mathlib, through `isCompactSet_ofSpace_iff`.
-/

@[expose] public section

universe u

namespace TopologyViaLogic.TopSystem

section Space

variable {X : Type u} [tX : TopologicalSpace X] {C : Set X}

theorem instTopologicalSpacePt_ofSpace :
    @Eq (TopologicalSpace X) (instTopologicalSpacePt (ofSpace X)) tX :=
  TopologicalSpace.ext (funext fun _ => propext (isOpen_ofSpace_pt_iff (X := X)))

/-- For a space, the book's compact sets are Mathlib's. -/
theorem isCompactSet_ofSpace_iff : (ofSpace X).IsCompactSet C ↔ IsCompact C :=
  (isCompactSet_iff_isCompact (D := ofSpace X)).trans <|
    Iff.of_eq (congrArg (fun t => @IsCompact X t C) instTopologicalSpacePt_ofSpace)

/-- In a Hausdorff space every set is saturated. -/
theorem saturation_eq_of_t2 [T2Space X] : (ofSpace X).saturation C = C :=
  subset_antisymm (by rintro y ⟨x, hx, h⟩; exact spec_iff_eq_of_t2.1 h ▸ hx) (subset_saturation _)

/-- Lemma 8.3.2. In a compact space all closed subsets are compact. -/
theorem isCompactSet_of_isClosed (hX : (ofSpace X).IsCompactSet (Set.univ : Set X))
    (hC : IsClosed C) : (ofSpace X).IsCompactSet C :=
  isCompactSet_ofSpace_iff.2 ((isCompactSet_ofSpace_iff.1 hX).of_isClosed_subset hC C.subset_univ)

/-- Lemma 8.3.3. In a Hausdorff space all compact subsets are closed. -/
theorem isClosed_of_isCompactSet [T2Space X] (hC : (ofSpace X).IsCompactSet C) : IsClosed C :=
  (isCompactSet_ofSpace_iff.1 hC).isClosed

end Space

/-- Theorem 8.3.1 (Heine-Borel). -/
theorem isCompactSet_Icc (x y : ℝ) : (ofSpace ℝ).IsCompactSet (Set.Icc x y : Set ℝ) :=
  isCompactSet_ofSpace_iff.2 isCompact_Icc

/-- Theorem 8.3.4. A subset of the line is compact iff it is closed and bounded. -/
theorem isCompactSet_real_iff {C : Set ℝ} :
    (ofSpace ℝ).IsCompactSet C ↔ IsClosed C ∧ ∃ x y, C ⊆ Set.Icc x y := by
  constructor
  · intro h
    have h' := isCompactSet_ofSpace_iff.1 h
    obtain ⟨x, hx⟩ := h'.bddBelow
    obtain ⟨y, hy⟩ := h'.bddAbove
    exact ⟨h'.isClosed, x, y, fun z hz => ⟨hx hz, hy hz⟩⟩
  · rintro ⟨h, x, y, hC⟩
    exact isCompactSet_ofSpace_iff.2 (isCompact_Icc.of_isClosed_subset h hC)

/-- Proposition 8.3.5. A nonempty compact subset of the line has a greatest and a least
element. -/
theorem exists_isGreatest_isLeast {C : Set ℝ} (hC : (ofSpace ℝ).IsCompactSet C)
    (hne : C.Nonempty) : (∃ m, IsGreatest C m) ∧ ∃ m, IsLeast C m :=
  ⟨(isCompactSet_ofSpace_iff.1 hC).exists_isGreatest hne,
    (isCompactSet_ofSpace_iff.1 hC).exists_isLeast hne⟩

/-- Theorem 8.3.6. A continuous function on a closed interval attains its bounds. The book does not
state the hypothesis `x ≤ y`. It is needed, because for `y < x` the interval is empty and there is
no `z₀`. -/
theorem exists_forall_le_of_continuousOn {x y : ℝ} (hxy : x ≤ y) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc x y)) : ∃ z₀ ∈ Set.Icc x y, ∀ z ∈ Set.Icc x y, f z ≤ f z₀ :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hxy) hf

/-- The remark after Proposition 8.4.1: the only compact open subset of the line is empty. -/
theorem eq_empty_of_isCompactSet_of_isOpen {U : Set ℝ} (hU : (ofSpace ℝ).IsCompactSet U)
    (hU' : IsOpen U) : U = ∅ := by
  have h := isCompactSet_ofSpace_iff.1 hU
  refine (isClopen_iff.1 ⟨h.isClosed, hU'⟩).resolve_right ?_
  rintro rfl
  obtain ⟨x, y, hxy⟩ := (isCompactSet_real_iff.1 hU).2
  exact (lt_add_one y).not_ge (hxy (Set.mem_univ (y + 1))).2

end TopologyViaLogic.TopSystem
