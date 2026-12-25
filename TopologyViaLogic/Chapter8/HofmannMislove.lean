module

public import Mathlib.Order.Zorn
public import TopologyViaLogic.Chapter7.Specialization
public import TopologyViaLogic.Chapter8.ScottOpenFilter

/-!
# Section 8.2: the Hofmann-Mislove Theorem

Lemma 8.2.1 is Zorn's Lemma, available in Mathlib as `zorn_le_nonempty₀`.
-/

@[expose] public section

open Order

universe u v

namespace TopologyViaLogic

/-- The heart of Lemma 8.2.2: an open outside a Scott open filter `F` lies below a prime
element outside `F`. -/
theorem IsScottOpenFilter.exists_prime {A : Type v} [Frame A] {F : Set A}
    (hF : IsScottOpenFilter F) {a : A} (ha : a ∉ F) :
    ∃ p, IsPrimeElem p ∧ a ≤ p ∧ p ∉ F := by
  obtain ⟨p, hap, hp⟩ := zorn_le_nonempty₀ (Fᶜ) (fun T hT hch b hb => by
    refine ⟨sSup T, fun h => ?_, fun c hc => le_sSup hc⟩
    obtain ⟨c, hc, hcF⟩ := hF.exists_mem_of_directed T ⟨b, hb⟩ hch.directedOn h
    exact hT hc hcF) a ha
  have hmax : ∀ b, ¬ b ≤ p → b ⊔ p ∈ F := fun b hb => by
    by_contra h
    exact hb (le_sup_left.trans (hp.2 h le_sup_right))
  refine ⟨p, isPrimeElem_iff.2 ⟨?_, fun b c hbc => ?_⟩, hap, hp.1⟩
  · rintro rfl
    exact hp.1 hF.top_mem
  · by_contra! h
    have := hF.inf_mem (hmax b h.1) (hmax c h.2)
    rw [← sup_inf_right, sup_eq_right.2 hbc] at this
    exact hp.1 this

namespace TopSystem

variable {D : TopSystem.{u, v}}

/-- The points satisfying every open in `F`. -/
def pointsOf (D : TopSystem.{u, v}) (F : Set D.Ω) : Set D.pt := {x | ∀ a ∈ F, D.sat x a}

theorem pointsOf_eq_iInter (F : Set D.Ω) : D.pointsOf F = ⋂ a ∈ F, D.extent a := by
  ext x; simp [pointsOf]

/-- Lemma 8.2.2. In a locale, every Scott open filter is the conjunction of the points
satisfying it. -/
theorem IsLocalic.conj_pointsOf (hD : D.IsLocalic) {F : Set D.Ω} (hF : IsScottOpenFilter F) :
    D.conj (D.pointsOf F) = F := by
  refine subset_antisymm (fun a ha => ?_) fun a ha x hx => hx a ha
  by_contra haF
  obtain ⟨p, hp, hap, hpF⟩ := hF.exists_prime haF
  obtain ⟨x, hx⟩ := (isLocalic_iff_bijective.1 hD).2 (pointOfPrime p hp)
  have hsat : ∀ b, D.sat x b ↔ ¬ b ≤ p := fun b => by rw [hx, pointOfPrime_apply]
  exact (hsat a).1 (ha x fun b hb => (hsat b).2 fun hbp => hpF (hF.upper hbp hb)) hap

/-- Lemma 8.2.2, the consequence: this set of points is compact. -/
theorem IsLocalic.isCompactSet_pointsOf (hD : D.IsLocalic) {F : Set D.Ω}
    (hF : IsScottOpenFilter F) : D.IsCompactSet (D.pointsOf F) := by
  rw [IsCompactSet, hD.conj_pointsOf hF]; exact hF

/-- The saturation `↑C` of a set of points. -/
def saturation (D : TopSystem.{u, v}) (C : Set D.pt) : Set D.pt := {y | ∃ x ∈ C, D.Spec x y}

theorem subset_saturation (C : Set D.pt) : C ⊆ D.saturation C := fun x hx => ⟨x, hx, .refl x⟩

/-- Lemma 8.2.3. -/
theorem conj_subset_conj_tfae (C C' : Set D.pt) : List.TFAE
    [D.conj C ⊆ D.conj C',
     ∀ y ∈ C', ∃ x ∈ C, D.Spec x y,
     D.saturation C' ⊆ D.saturation C] := by
  tfae_have 1 → 2 := by
    intro h y hy
    by_contra! hc
    have hp : sSup {a | ¬ D.sat y a} ∈ D.conj C := fun x hx => by
      have := hc x hx
      simp only [Spec, not_forall] at this
      obtain ⟨a, hxa, hya⟩ := this
      exact (sat_sSup _).2 ⟨a, hya, hxa⟩
    obtain ⟨a, ha, hya⟩ := (sat_sSup _).1 (h hp y hy)
    exact ha hya
  tfae_have 2 → 3 := by
    rintro h z ⟨y, hy, hyz⟩
    obtain ⟨x, hx, hxy⟩ := h y hy
    exact ⟨x, hx, hxy.trans hyz⟩
  tfae_have 3 → 1 := by
    intro h a ha y hy
    obtain ⟨x, hx, hxy⟩ := h (subset_saturation C' hy)
    exact hxy a (ha x hx)
  tfae_finish

/-- Lemma 8.2.4 (i), first half: `↑C` has the same conjunction as `C`. -/
@[simp] theorem conj_saturation (C : Set D.pt) : D.conj (D.saturation C) = D.conj C := by
  refine subset_antisymm (conj_anti (subset_saturation C)) ?_
  rintro a ha y ⟨x, hx, hxy⟩
  exact hxy a (ha x hx)

/-- Lemma 8.2.4 (i), second half: `↑C` is the greatest such set. -/
theorem subset_saturation_of_conj_eq {C C' : Set D.pt} (h : D.conj C' = D.conj C) :
    C' ⊆ D.saturation C :=
  ((conj_subset_conj_tfae C C').out 1 2 :) |>.1 h.ge

/-- Lemma 8.2.4 (ii). `↑C` is the intersection of the extents of the opens satisfied by `⋀C`. -/
theorem saturation_eq_pointsOf (C : Set D.pt) : D.saturation C = D.pointsOf (D.conj C) := by
  refine subset_antisymm ?_ (subset_saturation_of_conj_eq ?_)
  · rintro y ⟨x, hx, hxy⟩ a ha
    exact hxy a (ha x hx)
  · exact subset_antisymm (conj_anti fun x hx a ha => ha x hx) fun a ha x hx => hx a ha

theorem saturation_pointsOf (F : Set D.Ω) : D.saturation (D.pointsOf F) = D.pointsOf F := by
  refine subset_antisymm ?_ (subset_saturation _)
  rintro y ⟨x, hx, hxy⟩ a ha
  exact hxy a (hx a ha)

/-- Theorem 8.2.5, the Hofmann-Mislove Theorem. In a locale, Scott open filters of opens
correspond to compact saturated sets of points, with the order reversed. -/
def IsLocalic.hofmannMislove (hD : D.IsLocalic) :
    {F : Set D.Ω // IsScottOpenFilter F} ≃o
      {C : Set D.pt // D.IsCompactSet C ∧ D.saturation C = C}ᵒᵈ where
  toFun F := OrderDual.toDual
    ⟨D.pointsOf F.1, hD.isCompactSet_pointsOf F.2, saturation_pointsOf F.1⟩
  invFun C := ⟨D.conj (OrderDual.ofDual C).1, (OrderDual.ofDual C).2.1⟩
  left_inv F := Subtype.ext (hD.conj_pointsOf F.2)
  right_inv C := Subtype.ext <|
    (saturation_eq_pointsOf (OrderDual.ofDual C).1).symm.trans (OrderDual.ofDual C).2.2
  map_rel_iff' {F G} := by
    change D.pointsOf G.1 ⊆ D.pointsOf F.1 ↔ F.1 ⊆ G.1
    refine ⟨fun h => ?_, fun h x hx a ha => hx a (h ha)⟩
    rw [← hD.conj_pointsOf F.2, ← hD.conj_pointsOf G.2]
    exact conj_anti h

section Summary

/-! ### Theorem 8.2.6: the logic of compactness

Scott open filters are treated concretely as subsets, so that meets are intersections and
directed joins are unions; the pairing with opens in part (ii) is then membership. -/

variable {A : Type v} [Frame A]

/-- Theorem 8.2.6 (i), (iii): the empty meet. -/
theorem isScottOpenFilter_univ : IsScottOpenFilter (Set.univ : Set A) where
  upper := isUpperSet_univ
  finsetInf_mem _ _ := trivial
  exists_mem_of_directed _ hS _ _ := hS.imp fun _ h => ⟨h, trivial⟩

/-- Theorem 8.2.6 (i), (iii): binary meets. -/
theorem _root_.TopologyViaLogic.IsScottOpenFilter.inter {F G : Set A}
    (hF : IsScottOpenFilter F) (hG : IsScottOpenFilter G) : IsScottOpenFilter (F ∩ G) where
  upper := hF.upper.inter hG.upper
  finsetInf_mem S hS :=
    ⟨hF.finsetInf_mem S fun a ha => (hS a ha).1, hG.finsetInf_mem S fun a ha => (hS a ha).2⟩
  exists_mem_of_directed S hS hd h := by
    obtain ⟨a, ha, haF⟩ := hF.exists_mem_of_directed S hS hd h.1
    obtain ⟨b, hb, hbG⟩ := hG.exists_mem_of_directed S hS hd h.2
    obtain ⟨c, hc, hac, hbc⟩ := hd a ha b hb
    exact ⟨c, hc, hF.upper hac haF, hG.upper hbc hbG⟩

/-- Theorem 8.2.6 (i), (iii): directed joins. -/
theorem isScottOpenFilter_sUnion {T : Set (Set A)} (hne : T.Nonempty)
    (hd : DirectedOn (· ⊆ ·) T) (hT : ∀ F ∈ T, IsScottOpenFilter F) :
    IsScottOpenFilter (⋃₀ T) where
  toIsFilter := by
    refine .of_inf (isUpperSet_sUnion fun F hF => (hT F hF).upper) ?_ ?_
    · obtain ⟨F, hF⟩ := hne
      exact ⟨F, hF, (hT F hF).top_mem⟩
    · rintro a ⟨F, hF, ha⟩ b ⟨G, hG, hb⟩
      obtain ⟨H, hH, hFH, hGH⟩ := hd F hF G hG
      exact ⟨H, hH, (hT H hH).inf_mem (hFH ha) (hGH hb)⟩
  exists_mem_of_directed S hS hdS := by
    rintro ⟨F, hF, h⟩
    obtain ⟨a, ha, haF⟩ := (hT F hF).exists_mem_of_directed S hS hdS h
    exact ⟨a, ha, F, hF, haF⟩

/-- Theorem 8.2.6 (iv), (v): unions of sets of points give meets of filters. -/
theorem conj_sUnion (T : Set (Set D.pt)) : D.conj (⋃₀ T) = ⋂ C ∈ T, D.conj C := by
  ext a
  simp only [mem_conj, Set.mem_sUnion, Set.mem_iInter]
  exact ⟨fun h C hC x hx => h x ⟨C, hC, hx⟩, fun h x ⟨C, hC, hx⟩ => h C hC x hx⟩

/-- Theorem 8.2.6 (iv): in a locale, the filter of a downward directed intersection of compact
saturated sets is the directed join of their filters. -/
theorem IsLocalic.conj_sInter (hD : D.IsLocalic) {T : Set (Set D.pt)} (hne : T.Nonempty)
    (hd : DirectedOn (· ⊇ ·) T) (hT : ∀ C ∈ T, D.IsCompactSet C ∧ D.saturation C = C) :
    D.conj (⋂₀ T) = ⋃₀ (D.conj '' T) ∧ D.IsCompactSet (⋂₀ T) := by
  have hF : IsScottOpenFilter (⋃₀ (D.conj '' T)) := by
    refine isScottOpenFilter_sUnion (hne.image _) ?_ ?_
    · rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩
      obtain ⟨K, hK, h, h'⟩ := hd C hC C' hC'
      exact ⟨_, ⟨K, hK, rfl⟩, conj_anti h, conj_anti h'⟩
    · rintro _ ⟨C, hC, rfl⟩
      exact (hT C hC).1
  have hpts : D.pointsOf (⋃₀ (D.conj '' T)) = ⋂₀ T := by
    ext x
    constructor
    · intro hx C hC
      rw [← (hT C hC).2, saturation_eq_pointsOf]
      exact fun a ha => hx a ⟨_, ⟨C, hC, rfl⟩, ha⟩
    · rintro hx a ⟨_, ⟨C, hC, rfl⟩, ha⟩
      exact ha x (hx C hC)
  rw [← hpts]
  exact ⟨hD.conj_pointsOf hF, hD.isCompactSet_pointsOf hF⟩

end Summary

end TopSystem

end TopologyViaLogic
