module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import TopologyViaLogic.Chapter6.Cantor
public import TopologyViaLogic.Chapter6.Sum

/-!
# Chapter 6, Exercise 12: connectedness

A system is connected if it cannot be decomposed as a sum of two nontrivial parts. As in the book,
the empty system counts as connected. For spaces the notion agrees with `PreconnectedSpace` of
Mathlib, from which we take the proof that the connected subspaces of the line are the intervals.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁

namespace TopologyViaLogic

namespace TopSystem

variable {D : TopSystem.{u, v}}

/-- Exercise 12. A system is connected if `⊥` and `⊤` form its only complementary pair of opens. -/
def IsConnected (D : TopSystem.{u, v}) : Prop := ∀ a b : D.Ω, IsCompl a b → a = ⊥ ∨ a = ⊤

/-- Exercise 12. In terms of Proposition 6.3.4: a system is connected iff in every decomposition as
a sum of two open subsystems one of the two summands is given by `⊥`. -/
theorem isConnected_iff_forall_isPartition :
    D.IsConnected ↔ ∀ a : Bool → D.Ω, IsPartition a → ∃ i, a i = ⊥ := by
  constructor
  · intro h a ha
    have hc : IsCompl (a true) (a false) := isPartition_cond_iff.1 <| by
      have : (fun t : Bool => cond t (a true) (a false)) = a := funext fun t => by cases t <;> rfl
      rwa [this]
    rcases h _ _ hc with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, by simpa [h] using hc.inf_eq_bot⟩
  · intro h a b hab
    obtain ⟨_ | _, hi⟩ := h _ (isPartition_cond_iff.2 hab)
    · have hi : b = ⊥ := hi
      exact .inr (by simpa [hi] using hab.sup_eq_top)
    · exact .inl hi

/-- Exercise 12. A connected system has no nontrivial decomposition as a sum. -/
theorem IsConnected.exists_summand_eq_bot (h : D.IsConnected) {E : Bool → TopSystem.{u₁, v₁}}
    (e : Homeo (sum E) D) : ∃ i, e.summand i = ⊥ :=
  isConnected_iff_forall_isPartition.1 h _ e.isPartition_summand

section Spaces

variable {X : Type u} [TopologicalSpace X]

/-- Exercise 12. A space is connected iff the empty set and the whole space are its only
clopens. -/
theorem isConnected_ofSpace_iff_isClopen :
    (ofSpace X).IsConnected ↔ ∀ s : Set X, IsClopen s → s = ∅ ∨ s = Set.univ := by
  constructor
  · intro h s hs
    refine (h (⟨s, hs.isOpen⟩ : Opens X) (⟨sᶜ, hs.compl.isOpen⟩ : Opens X) ?_).imp
      (congrArg fun U : Opens X => (U : Set X)) (congrArg fun U : Opens X => (U : Set X))
    exact isCompl_iff.2 ⟨disjoint_iff.2 (Opens.ext (Set.inter_compl_self s)),
      codisjoint_iff.2 (Opens.ext (Set.union_compl_self s))⟩
  · intro h (U : Opens X) (V : Opens X) hUV
    have hc : (U : Set X)ᶜ = V := (isCompl_iff.2
      ⟨disjoint_iff.2 (congrArg (fun U : Opens X => (U : Set X)) hUV.inf_eq_bot),
        codisjoint_iff.2 (congrArg (fun U : Opens X => (U : Set X)) hUV.sup_eq_top)⟩ :
        IsCompl (U : Set X) V).compl_eq
    exact (h U ⟨isOpen_compl_iff.1 (hc ▸ V.isOpen), U.isOpen⟩).imp
      (fun h => Opens.ext h) fun h => Opens.ext h

/-- For spaces, this is the notion of Mathlib that admits the empty space. -/
theorem isConnected_ofSpace_iff : (ofSpace X).IsConnected ↔ PreconnectedSpace X :=
  isConnected_ofSpace_iff_isClopen.trans preconnectedSpace_iff_clopen.symm

/-- Exercise 12 (i). A subspace of the line is connected iff it is an interval. -/
theorem isConnected_real_iff {I : Set ℝ} :
    (ofSpace I).IsConnected ↔ ∀ x y z, x < y → y < z → x ∈ I → z ∈ I → y ∈ I := by
  rw [isConnected_ofSpace_iff, ← isPreconnected_iff_preconnectedSpace,
    isPreconnected_iff_ordConnected]
  constructor
  · exact fun h x y z hxy hyz hx hz => h.out hx hz ⟨hxy.le, hyz.le⟩
  · refine fun h => ⟨fun x hx z hz y hy => ?_⟩
    rcases hy.1.eq_or_lt with rfl | h1
    · exact hx
    rcases hy.2.eq_or_lt with rfl | h2
    · exact hz
    exact h x y z h1 h2 hx hz

/-- Exercise 12 (i). The only clopen subsets of the line are the empty set and the line. -/
theorem isClopen_real_iff {s : Set ℝ} : IsClopen s ↔ s = ∅ ∨ s = Set.univ := isClopen_iff

end Spaces

/-- Exercise 12 (ii). The Kahn domain is connected: an open that contains the empty list is the
whole space. -/
theorem isConnected_kahn (X : Type u) : (kahn X).IsConnected := by
  intro (a : KahnFrame X) (b : KahnFrame X) hab
  have key {a : KahnFrame X} (h : a.Mem ⟨[]⟩) : a = ⊤ :=
    top_le_iff.1 (KahnFrame.le_iff.2 fun l _ => h.mono List.nil_prefix)
  have hsup : a ⊔ b = (⊤ : KahnFrame X) := hab.sup_eq_top
  have hinf : a ⊓ b = (⊥ : KahnFrame X) := hab.inf_eq_bot
  have h : (a ⊔ b : KahnFrame X).Mem ⟨[]⟩ := hsup ▸ KahnFrame.mem_top _
  rcases h with h | h
  · exact .inr (key h)
  · refine .inl ?_
    rwa [key h, inf_top_eq] at hinf

/-- Exercise 12 (iii). `2^ω` is totally separated: distinct points lie in complementary opens. -/
theorem exists_isCompl_cantor {f g : ℕ → Bool} (h : f ≠ g) :
    ∃ a b : cantor.Ω, IsCompl a b ∧ cantor.sat f a ∧ cantor.sat g b := by
  obtain ⟨n, hn⟩ := Function.ne_iff.1 h
  refine ⟨_, _, TotalBits.isCompl_bit n (f n), cantor_sat_bit.2 rfl, cantor_sat_bit.2 ?_⟩
  revert hn
  cases f n <;> cases g n <;> simp

/-- Exercise 12 (iii). `2^ω` is not connected. -/
theorem not_isConnected_cantor : ¬ cantor.IsConnected := by
  intro h
  have hne : (fun _ : ℕ => false) ≠ fun _ => true := fun h => Bool.false_ne_true (congrFun h 0)
  obtain ⟨a, b, hab, hf, hg⟩ := exists_isCompl_cantor hne
  rcases h a b hab with rfl | rfl
  · exact not_sat_bot hf
  · have : b = ⊥ := by simpa using hab.inf_eq_bot
    exact not_sat_bot (this ▸ hg)

/-- Exercise 12 (iii). The same for the points of `2^ω` as a space. -/
theorem exists_isClopen_cantor {f g : ℕ → Bool} (h : f ≠ g) :
    ∃ s : Set (ℕ → Bool), IsClopen s ∧ f ∈ s ∧ g ∉ s := by
  obtain ⟨n, hn⟩ := Function.ne_iff.1 h
  exact ⟨(fun f => f n) ⁻¹' {f n}, (isClopen_discrete _).preimage (continuous_apply n), rfl,
    fun h => hn (Eq.symm h)⟩

end TopSystem

end TopologyViaLogic
