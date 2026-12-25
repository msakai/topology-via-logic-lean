module

public import Mathlib.Topology.Order.ScottTopology
public import TopologyViaLogic.Chapter5.Locale
public import TopologyViaLogic.Chapter5.Space

/-!
# Section 8.1: Scott open filters and compactness
-/

@[expose] public section

open Order Topology

universe u v u₁ v₁

namespace TopologyViaLogic

section Filter

variable {A : Type v} [Frame A]

/-- A Scott open filter: a filter that is inaccessible by directed joins. -/
structure IsScottOpenFilter (F : Set A) : Prop extends IsFilter F where
  exists_mem_of_directed : ∀ S : Set A, S.Nonempty → DirectedOn (· ≤ ·) S →
    sSup S ∈ F → ∃ a ∈ S, a ∈ F

/-- `IsScottOpenFilter` agrees with being a filter that is open in Mathlib's Scott topology. -/
theorem isScottOpenFilter_iff_isOpen {F : Set A} :
    IsScottOpenFilter F ↔ IsFilter F ∧ IsOpen[Topology.scott A Set.univ] F := by
  let _ : TopologicalSpace A := Topology.scott A Set.univ
  have _ : Topology.IsScott A Set.univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
    dirSupInaccOn_univ]
  constructor
  · refine fun h => ⟨h.toIsFilter, h.upper, fun S hS hd a ha haF => ?_⟩
    obtain ⟨b, hb, hbF⟩ := h.exists_mem_of_directed S hS hd (ha.sSup_eq ▸ haF)
    exact ⟨b, hb, hbF⟩
  · rintro ⟨hF, -, h⟩
    refine ⟨hF, fun S hS hd hmem => ?_⟩
    obtain ⟨b, hb, hbF⟩ := h hS hd (isLUB_sSup S) hmem
    exact ⟨b, hb, hbF⟩

/-- Proposition 8.1.1. Scott open filters are the true-kernels of the functions to `Prop`
preserving finite meets and directed joins. -/
def scottOpenFilterEquiv : {F : Set A // IsScottOpenFilter F} ≃
    {f : A → Prop // (∀ S : Finset A, f (S.inf id) ↔ ∀ a ∈ S, f a) ∧
      ∀ S : Set A, S.Nonempty → DirectedOn (· ≤ ·) S → (f (sSup S) ↔ ∃ a ∈ S, f a)} where
  toFun F := ⟨(· ∈ F.1),
    fun S => ⟨fun h _ ha => F.2.upper (Finset.inf_le (f := id) ha) h, F.2.finsetInf_mem S⟩,
    fun S hS hd => ⟨F.2.exists_mem_of_directed S hS hd,
      fun ⟨_, ha, haF⟩ => F.2.upper (le_sSup ha) haF⟩⟩
  invFun f := ⟨{a | f.1 a},
    { upper := fun a b hab ha => by
        classical
        have h := f.2.1 {a, b}
        have e : ({a, b} : Finset A).inf id = a := by simpa using hab
        rw [e] at h
        exact h.1 ha b (by simp)
      finsetInf_mem := fun S => (f.2.1 S).2
      exists_mem_of_directed := fun S hS hd => (f.2.2 S hS hd).1 }⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem exists_ub_of_finset {S : Set A} (hS : S.Nonempty) (hd : DirectedOn (· ≤ ·) S)
    (T : Finset A) (hT : ↑T ⊆ S) : ∃ b ∈ S, ∀ a ∈ T, a ≤ b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact hS.imp fun _ h => ⟨h, by simp⟩
  | insert a T _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hT
    obtain ⟨b, hb, hTb⟩ := ih hT.2
    obtain ⟨c, hc, hac, hbc⟩ := hd a hT.1 b hb
    refine ⟨c, hc, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hac
    · exact (hTb x hx).trans hbc

/-- Proposition 8.1.2. For an upper set, inaccessibility by directed joins is the finite
subcover property. -/
theorem directed_iff_finite {F : Set A} (hF : IsUpperSet F) :
    (∀ S : Set A, S.Nonempty → DirectedOn (· ≤ ·) S → sSup S ∈ F → ∃ a ∈ S, a ∈ F) ↔
      ∀ X : Set A, sSup X ∈ F → ∃ X' : Finset A, ↑X' ⊆ X ∧ X'.sup id ∈ F := by
  classical
  constructor
  · intro h X hX
    obtain ⟨_, ⟨X', hX', rfl⟩, hmem⟩ := h {a | ∃ X' : Finset A, ↑X' ⊆ X ∧ X'.sup id = a}
      ⟨_, ∅, by simp, rfl⟩ (by
        rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
        exact ⟨_, ⟨S ∪ T, by simp [hS, hT], rfl⟩, Finset.sup_mono Finset.subset_union_left,
          Finset.sup_mono Finset.subset_union_right⟩)
      (hF (sSup_le fun a ha => le_sSup ⟨{a}, by simpa using ha, by simp⟩) hX)
    exact ⟨X', hX', hmem⟩
  · intro h S hS hd hmem
    obtain ⟨X', hX', hmem'⟩ := h S hmem
    obtain ⟨b, hb, hle⟩ := exists_ub_of_finset hS hd X' hX'
    exact ⟨b, hb, hF (Finset.sup_le hle) hmem'⟩

end Filter

namespace TopSystem

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

/-- Proposition 8.1.3. The conjunction `⋀C` of a set of points, as a set of opens. -/
def conj (D : TopSystem.{u, v}) (C : Set D.pt) : Set D.Ω := {a | ∀ x ∈ C, D.sat x a}

@[simp] theorem mem_conj {C : Set D.pt} {a : D.Ω} : a ∈ D.conj C ↔ ∀ x ∈ C, D.sat x a := Iff.rfl

theorem mem_conj_iff_subset {C : Set D.pt} {a : D.Ω} : a ∈ D.conj C ↔ C ⊆ D.extent a := Iff.rfl

/-- The conjunction of any set of points is a filter. -/
theorem isFilter_conj (C : Set D.pt) : IsFilter (D.conj C) where
  upper _ _ hab ha x hx := sat_mono hab (ha x hx)
  finsetInf_mem S hS x hx := (sat_finsetInf S).2 fun a ha => hS a ha x hx

/-- Definition 8.1.4. A set of points is compact if its conjunction is a Scott open filter. -/
def IsCompactSet (D : TopSystem.{u, v}) (C : Set D.pt) : Prop := IsScottOpenFilter (D.conj C)

/-- The Heine-Borel form of compactness. -/
theorem isCompactSet_iff_finite {C : Set D.pt} : D.IsCompactSet C ↔
    ∀ S : Set D.Ω, C ⊆ D.extent (sSup S) →
      ∃ S' : Finset D.Ω, ↑S' ⊆ S ∧ C ⊆ D.extent (S'.sup id) := by
  have h := directed_iff_finite (isFilter_conj C).upper
  exact ⟨fun hC => h.1 hC.exists_mem_of_directed, fun hC => ⟨isFilter_conj C, h.2 hC⟩⟩

/-- Compactness agrees with Mathlib's `IsCompact` for the topology of extents. -/
theorem isCompactSet_iff_isCompact {C : Set D.pt} : D.IsCompactSet C ↔ IsCompact C := by
  classical
  rw [isCompactSet_iff_finite]
  constructor
  · intro h
    refine isCompact_of_finite_subcover fun {ι} U hU hCU => ?_
    choose a ha using hU
    obtain ⟨S', hS', hC⟩ := h (Set.range a) fun x hx => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hCU hx)
      exact (sat_sSup _).2 ⟨a i, ⟨i, rfl⟩, by rw [← ha i] at hi; exact hi⟩
    obtain ⟨t, rfl⟩ : ∃ t : Finset ι, t.image a = S' :=
      Finset.subset_set_image_iff.1 ((Set.image_univ (f := a)).symm ▸ hS') |>.imp fun _ h => h.2
    refine ⟨t, fun x hx => ?_⟩
    have hx' := hC hx
    rw [mem_extent, Finset.sup_id_eq_sSup, sat_sSup] at hx'
    obtain ⟨b, hb, hxb⟩ := hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact Set.mem_iUnion₂.2 ⟨i, hi, by rw [← ha i]; exact hxb⟩
  · intro h S hS
    obtain ⟨t, ht⟩ := h.elim_finite_subcover (fun a : S => D.extent a.1)
      (fun a => isOpen_extent a.1) fun x hx => by
        obtain ⟨a, ha, hxa⟩ := (sat_sSup S).1 (hS hx)
        exact Set.mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩
    refine ⟨t.image Subtype.val, by simp, fun x hx => ?_⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact sat_mono (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ha)) hxa

/-- Proposition 8.1.3 (i). The conjunction of a finite set of points is a Scott open filter. -/
theorem isCompactSet_of_finite {C : Set D.pt} (hC : C.Finite) : D.IsCompactSet C :=
  isCompactSet_iff_isCompact.2 hC.isCompact

/-- Proposition 8.1.3 (ii). -/
theorem conj_anti {C C' : Set D.pt} (h : C ⊆ C') : D.conj C' ⊆ D.conj C :=
  fun _ ha x hx => ha x (h hx)

/-- Proposition 8.1.5. Continuous maps preserve compactness. -/
theorem IsCompactSet.image (f : Hom D E) {C : Set D.pt} (hC : D.IsCompactSet C) :
    E.IsCompactSet (f.pt '' C) := by
  have key : ∀ b, b ∈ E.conj (f.pt '' C) ↔ f.Ω b ∈ D.conj C := fun b => by
    simp only [mem_conj, Set.forall_mem_image, f.sat_iff]
  refine ⟨isFilter_conj _, fun S hS hd hmem => ?_⟩
  rw [key, map_sSup] at hmem
  obtain ⟨_, ⟨b, hb, rfl⟩, hbC⟩ := hC.exists_mem_of_directed _ (hS.image _)
    (directedOn_image.2 (hd.mono' fun _ _ _ _ h => OrderHomClass.mono f.Ω h)) hmem
  exact ⟨b, hb, (key b).2 hbC⟩

end TopSystem

end TopologyViaLogic
