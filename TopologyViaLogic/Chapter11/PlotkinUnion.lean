module

public import TopologyViaLogic.Chapter9.StoneSpace
public import TopologyViaLogic.Chapter11.Plotkin

/-!
# Section 11.4, second part: the empty set and unions

* Proposition 11.4.6: the empty set is an isolated point of the Plotkin power domain, and the rest
  is presented by the additional relation `◇true = true`.
* Definition 11.4.7 and Proposition 11.4.8: the inclusion order on Plotkin sets, whose binary joins
  are the point part of a continuous map.
* Examples 11.4.9 and 11.4.10.
-/

@[expose] public section

open Order TopologicalSpace

universe u v w u₁ v₁

namespace TopologyViaLogic

section Relations

variable {K : Type v} [Lattice K] [BoundedOrder K]

/-- The relations of Proposition 11.4.6: those of the Plotkin power locale and `◇true = true`. -/
def PlotkinPosRel (K : Type v) [Lattice K] [BoundedOrder K] :
    FreeFrame (K ⊕ K) → FreeFrame (K ⊕ K) → Prop :=
  AddRel (PlotkinRel K) ⊤ (.of (.inr ⊤))

theorem isCoherentRel_plotkinPosRel : IsCoherentRel (PlotkinPosRel K) :=
  isCoherentRel_plotkinRel.addRel .top (.of _)

theorem validates_plotkinPosRel_iff {B : Type w} [Frame B] {φ : K ⊕ K → B} :
    Validates (PlotkinPosRel K) φ ↔ Validates (PlotkinRel K) φ ∧ φ (.inr ⊤) = ⊤ := by
  rw [PlotkinPosRel, validates_addRel_iff, map_top, FreeFrame.lift_of, top_le_iff]

/-- Proposition 11.4.6, the proof: `□false` and `◇true` are complements. -/
theorem PlotkinModel.isCompl {B : Type w} [Frame B] {β δ : K → B} (h : PlotkinModel β δ)
    (top : β ⊤ = ⊤) : IsCompl (β ⊥) (δ ⊤) := by
  rw [isCompl_iff, disjoint_iff_inf_le, codisjoint_iff_le_sup]
  constructor
  · exact (h.box_dia ⊥ ⊤).trans (by rw [bot_inf_eq, h.dia_bot])
  · exact top.ge.trans (by simpa using h.box_sup ⊥ ⊤)

/-- Proposition 11.4.6: instead of `◇true = true` one can add the relation `□false = false`. -/
theorem validates_plotkinPosRel_iff_box {B : Type w} [Frame B] {φ : K ⊕ K → B} :
    Validates (PlotkinPosRel K) φ ↔ Validates (AddRel (PlotkinRel K) (.of (.inl ⊥)) ⊥) φ := by
  rw [validates_plotkinPosRel_iff, validates_addRel_iff, map_bot, FreeFrame.lift_of, le_bot_iff]
  refine and_congr_right fun h => ?_
  obtain ⟨h, top⟩ := validates_plotkinRel_iff.1 h
  have hc := h.isCompl top
  exact ⟨fun h' => by simpa [h'] using hc.inf_eq_bot, fun h' => by simpa [h'] using hc.sup_eq_top⟩

end Relations

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}}

section EmptySet

/-! ### Proposition 11.4.6 -/

variable [IsCoherentFrame D.Ω]

/-- Proposition 11.4.6: the locale of non-empty Plotkin sets. -/
def plotkinPos (D : TopSystem.{u, v}) [IsCoherentFrame D.Ω] : TopSystem.{v, v} :=
  ofFrame (Fr (PlotkinPosRel (Compacts D.Ω)))

theorem isSpectral_plotkinPos : (plotkinPos D).IsSpectral :=
  ⟨isLocalic_ofFrame _, isCoherentRel_plotkinPosRel.isCoherentFrame⟩

/-- The one point space. -/
abbrev onePoint : TopSystem.{v, v} := ofSpace PUnit.{v + 1}

/-- The empty Plotkin set, as a map from the one point space. -/
def emptyMap (D : TopSystem.{u, v}) [IsCoherentFrame D.Ω] : Hom onePoint.{v} (plotkin D) :=
  homOfIsOpen (fun _ => setPt ∅) fun _ => isOpen_discrete _

theorem validates_plotkinPos :
    Validates (PlotkinRel (Compacts D.Ω)) (Fr.of (PlotkinPosRel (Compacts D.Ω))) :=
  (validates_plotkinPosRel_iff.1 Fr.validates_of).1

/-- The inclusion of the non-empty Plotkin sets. -/
def posMap (D : TopSystem.{u, v}) [IsCoherentFrame D.Ω] : Hom (plotkinPos D) (plotkin D) :=
  (homFrameEquiv _ _).symm (Fr.lift (Fr.of (PlotkinPosRel (Compacts D.Ω))) validates_plotkinPos)

theorem posMap_Ω_of (g : Compacts D.Ω ⊕ Compacts D.Ω) :
    (posMap D).Ω (Fr.of (PlotkinRel (Compacts D.Ω)) g) = Fr.of (PlotkinPosRel _) g :=
  Fr.lift_of _ validates_plotkinPos g

theorem posMap_Ω_surjective : Function.Surjective (posMap D).Ω := fun U => by
  obtain ⟨c, rfl⟩ := Fr.mk_surjective U
  refine ⟨Fr.mk _ c, (Fr.lift_mk _ validates_plotkinPos c).trans ?_⟩
  rw [Fr.lift_of_eq_mk]

theorem sat_emptyMap {x : PUnit} {U : (plotkin D).Ω} :
    onePoint.sat x ((emptyMap D).Ω U) ↔ (plotkin D).sat (setPt ∅) U := (emptyMap D).sat_iff x U

theorem sat_posMap {y : (plotkinPos D).pt} {g : Compacts D.Ω ⊕ Compacts D.Ω} :
    (plotkin D).sat ((posMap D).pt y) (Fr.of (PlotkinRel (Compacts D.Ω)) g) ↔
      (plotkinPos D).sat y (Fr.of (PlotkinPosRel (Compacts D.Ω)) g) := by
  refine ((posMap D).sat_iff y _).symm.trans ?_
  rw [posMap_Ω_of]

theorem posMap_Ω_dia : (posMap D).Ω (plotkinDia ⊤) = ⊤ :=
  (posMap_Ω_of _).trans (validates_plotkinPosRel_iff.1
    (Fr.validates_of (R := PlotkinPosRel (Compacts D.Ω)))).2

theorem isCompl_plotkin : IsCompl (plotkinBox (D := D) ⊥) (plotkinDia ⊤) :=
  plotkinModel_plotkin.1.isCompl plotkinModel_plotkin.2

theorem posMap_Ω_box : (posMap D).Ω (plotkinBox ⊥) = ⊥ := by
  have := (isCompl_plotkin (D := D)).map (posMap D).Ω
  rw [posMap_Ω_dia] at this
  exact inf_top_eq (a := (posMap D).Ω (plotkinBox ⊥)) ▸ this.inf_eq_bot

/-- A point of `P_P D` other than the empty set comes from `P_P⁺ D`. -/
theorem exists_posMap_eq {z : (plotkin D).pt} (hz : (plotkin D).sat z (plotkinDia ⊤)) :
    ∃ y, (posMap D).pt y = z := by
  refine ⟨ptOfModel (fun g => (plotkin D).sat z (Fr.of _ g))
    (validates_plotkinPosRel_iff.2 ⟨validates_sat z, eq_true hz⟩), ?_⟩
  exact pt_presented_ext (R := PlotkinRel (Compacts D.Ω)) fun g =>
    sat_posMap.trans (sat_ptOfModel (R := PlotkinPosRel (Compacts D.Ω)) (g := g))

/-- Proposition 11.4.6: `P_P D ≅ {∅} + P_P⁺ D`. -/
noncomputable def IsSpectral.plotkinHomeo (hD : D.IsSpectral) :
    Homeo (add onePoint.{v} (plotkinPos D)) (plotkin D) :=
  .ofBijective (addDesc (emptyMap D) (posMap D))
    (by
      have hpos (y) : (plotkin D).sat ((posMap D).pt y) (plotkinDia ⊤) :=
        ((posMap D).sat_iff y _).1 (by rw [posMap_Ω_dia]; exact sat_top)
      have hemp : ¬ (plotkin D).sat (setPt ∅) (plotkinDia ⊤) := fun h => by
        simpa using sat_setPt_dia.1 h
      constructor
      · rintro (x | y) (x' | y') h
        · rfl
        · have h : setPt ∅ = (posMap D).pt y' := h
          exact (hemp (h ▸ hpos y')).elim
        · have h : (posMap D).pt y = setPt ∅ := h
          exact (hemp (h ▸ hpos y)).elim
        · have h : (posMap D).pt y = (posMap D).pt y' := h
          refine congrArg Sum.inr (pt_presented_ext (R := PlotkinPosRel (Compacts D.Ω)) fun g => ?_)
          exact sat_posMap.symm.trans ((by rw [h]) : _ ↔ _) |>.trans sat_posMap
      · intro z
        by_cases hz : (plotkin D).sat z (plotkinDia ⊤)
        · obtain ⟨y, rfl⟩ := exists_posMap_eq hz
          exact ⟨.inr y, rfl⟩
        · obtain ⟨X, _, rfl⟩ := hD.exists_setPt z
          have : X = ∅ := by
            by_contra hX
            obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hX
            exact hz (sat_setPt_dia.2 ⟨x, hx, sat_top⟩)
          subst this
          exact ⟨.inl ⟨⟩, rfl⟩)
    (by
      have hs := isSpectral_plotkin.isSpatial (D := plotkin D)
      constructor
      · intro U V h
        have h1 : (emptyMap D).Ω U = (emptyMap D).Ω V := congrArg Prod.fst h
        have h2 : (posMap D).Ω U = (posMap D).Ω V := congrArg Prod.snd h
        refine hs.ext fun z => ?_
        by_cases hz : (plotkin D).sat z (plotkinDia ⊤)
        · obtain ⟨y, rfl⟩ := exists_posMap_eq hz
          rw [← (posMap D).sat_iff, ← (posMap D).sat_iff, h2]
        · obtain ⟨X, _, rfl⟩ := hD.exists_setPt z
          have : X = ∅ := by
            by_contra hX
            obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hX
            exact hz (sat_setPt_dia.2 ⟨x, hx, sat_top⟩)
          subst this
          rw [← sat_emptyMap (x := ⟨⟩), ← sat_emptyMap (x := ⟨⟩), h1]
      · rintro ⟨U, W⟩
        obtain ⟨V, rfl⟩ := posMap_Ω_surjective W
        by_cases hU : onePoint.sat PUnit.unit U
        · refine ⟨V ⊔ plotkinBox ⊥, Prod.ext ?_ ?_⟩
          · refine (isSpatial_ofSpace _).ext fun x => iff_of_true ?_ hU
            exact sat_emptyMap.2 (sat_mono le_sup_right (sat_setPt_box.2 (by simp)))
          · change (posMap D).Ω (V ⊔ plotkinBox ⊥) = _
            rw [map_sup, posMap_Ω_box, sup_bot_eq]
        · refine ⟨V ⊓ plotkinDia ⊤, Prod.ext ?_ ?_⟩
          · refine (isSpatial_ofSpace _).ext fun x => iff_of_false (fun h => ?_) hU
            simpa using sat_setPt_dia.1 (sat_inf.1 (sat_emptyMap.1 h)).2
          · change (posMap D).Ω (V ⊓ plotkinDia ⊤) = _
            rw [map_inf, posMap_Ω_dia, inf_top_eq])

/-- The points of `P_P⁺ D` are the non-empty Plotkin sets. -/
theorem IsSpectral.existsUnique_posMap (hD : D.IsSpectral) (y : (plotkinPos D).pt) :
    ∃! X : Set D.pt, D.IsPlotkinSet X ∧ X.Nonempty ∧ setPt X = (posMap D).pt y := by
  obtain ⟨X, hX, h⟩ := hD.exists_setPt ((posMap D).pt y)
  have : (plotkin D).sat ((posMap D).pt y) (plotkinDia ⊤) :=
    ((posMap D).sat_iff y _).1 (by rw [posMap_Ω_dia]; exact sat_top)
  rw [← h] at this
  obtain ⟨x, hx, _⟩ := sat_setPt_dia.1 this
  exact ⟨X, ⟨hX, ⟨x, hx⟩, h⟩, fun Y hY => hY.1.eq_of_setPt_eq hX (hY.2.2.trans h.symm)⟩

theorem exists_posMap_setPt {X : Set D.pt} (hX : X.Nonempty) :
    ∃ y, (posMap D).pt y = setPt X :=
  exists_posMap_eq (sat_setPt_dia.2 (hX.imp fun _ hx => ⟨hx, sat_top⟩))

/-- If `D` has a bottom `⊥`, then `{⊥}` is the bottom of `P_P⁺ D`. -/
theorem IsSpectral.isBottom_plotkinPos (hD : D.IsSpectral) {b : D.pt} (hb : D.IsBottom b)
    {y : (plotkinPos D).pt} (hy : (posMap D).pt y = setPt {b}) : (plotkinPos D).IsBottom y := by
  refine isSpectral_plotkinPos.isSpatial.isBottom_iff.2 fun z => ?_
  obtain ⟨Z, ⟨_, ⟨x, hx⟩, hZ⟩, _⟩ := hD.existsUnique_posMap z
  refine (spec_presented_iff (R := PlotkinPosRel (Compacts D.Ω))).2 fun g hg => ?_
  have hg : (plotkin D).sat (setPt {b}) (Fr.of _ g) := hy ▸ sat_posMap.2 hg
  refine sat_posMap.1 (hZ ▸ ?_)
  rcases g with a | a
  · have ha := (hb a.1).1 (sat_setPt_box.1 hg b rfl)
    exact sat_setPt_box.2 fun x _ => ha ▸ sat_top
  · obtain ⟨_, rfl, hba⟩ := sat_setPt_dia.1 hg
    exact sat_setPt_dia.2 ⟨x, hx, (hb a.1).1 hba ▸ sat_top⟩

end EmptySet

section Union

/-! ### Definition 11.4.7 and Proposition 11.4.8 -/

/-- Definition 11.4.7: the Plotkin closure of the union of two Plotkin sets. The order `X ≤ Y` of
the book is the inclusion order of the subtype. -/
def plotkinUnion (X Y : {X : Set D.pt // D.IsPlotkinSet X}) : {X : Set D.pt // D.IsPlotkinSet X} :=
  ⟨D.plotkinClosure (X.1 ∪ Y.1), IsCompactSet.isPlotkinSet (isCompactSet_iff_isCompact.2
    ((isCompactSet_iff_isCompact.1 X.2.compact).union (isCompactSet_iff_isCompact.1 Y.2.compact)))⟩

/-- Definition 11.4.7: `X ⊻ Y` is the binary join for the inclusion order. -/
theorem isLUB_plotkinUnion (X Y : {X : Set D.pt // D.IsPlotkinSet X}) :
    IsLUB {X, Y} (plotkinUnion X Y) := by
  constructor
  · rintro _ (rfl | rfl)
    · exact Set.subset_union_left.trans (subset_plotkinClosure _)
    · exact Set.subset_union_right.trans (subset_plotkinClosure _)
  · intro Z hZ
    have h1 : X.1 ⊆ Z.1 := hZ (by simp)
    have h2 : Y.1 ⊆ Z.1 := hZ (by simp)
    exact (plotkinClosure_mono (Set.union_subset h1 h2)).trans Z.2.eq.le

/-- The empty set is a Plotkin set. -/
theorem isPlotkinSet_empty : D.IsPlotkinSet ∅ :=
  ⟨isCompactSet_of_finite Set.finite_empty, by simp⟩

/-- Definition 11.4.7: the empty set is the empty join. -/
theorem isLeast_plotkin_empty :
    IsLeast Set.univ (⟨∅, isPlotkinSet_empty⟩ : {X : Set D.pt // D.IsPlotkinSet X}) :=
  ⟨trivial, fun X _ => Set.empty_subset X.1⟩

variable [IsCoherentFrame D.Ω]

/-- The inverse image function of Proposition 11.4.8 on generators. -/
def unionGen : Compacts D.Ω ⊕ Compacts D.Ω → (prod (plotkin D) (plotkin D)).Ω :=
  Sum.elim (fun a => (tmul (plotkinBox a) (plotkinBox a) : Tensor (plotkin D).Ω (plotkin D).Ω))
    fun a => (tmul (plotkinDia a) ⊤ ⊔ tmul ⊤ (plotkinDia a) : Tensor (plotkin D).Ω (plotkin D).Ω)

theorem sat_unionGen {X Y : Set D.pt} {g : Compacts D.Ω ⊕ Compacts D.Ω} :
    (prod (plotkin D) (plotkin D)).sat (setPt X, setPt Y) (unionGen g) ↔
      (plotkin D).sat (setPt (X ∪ Y)) (Fr.of (PlotkinRel (Compacts D.Ω)) g) := by
  rcases g with a | a
  · refine (prod_sat_tmul (D := plotkin D) (E := plotkin D) _ _ _ _).trans (Iff.trans ?_
      sat_setPt_box.symm)
    rw [sat_setPt_box, sat_setPt_box]
    exact Set.forall_mem_union.symm
  · let ψ : FrameHom (Tensor (plotkin D).Ω (plotkin D).Ω) Prop :=
      (prod (plotkin D) (plotkin D)).sat (setPt X, setPt Y)
    refine (iff_of_eq (map_sup ψ (tmul (plotkinDia a) ⊤) (tmul ⊤ (plotkinDia a)))).trans
      (Iff.trans ?_ sat_setPt_dia.symm)
    refine (or_congr (prod_sat_tmul (D := plotkin D) (E := plotkin D) _ _ _ _)
      (prod_sat_tmul (D := plotkin D) (E := plotkin D) _ _ _ _)).trans ?_
    rw [sat_setPt_dia, sat_setPt_dia, and_iff_left sat_top, and_iff_right sat_top]
    exact Set.exists_mem_union.symm

theorem IsSpectral.validates_unionGen (hD : D.IsSpectral) :
    Validates (PlotkinRel (Compacts D.Ω)) (unionGen (D := D)) := by
  have hP := isSpectral_plotkin (D := D)
  refine (hP.isSpatial.prod hP.isSpatial hP.isLocallyCompact).validates ?_
  rintro ⟨x, y⟩
  obtain ⟨X, _, rfl⟩ := hD.exists_setPt x
  obtain ⟨Y, _, rfl⟩ := hD.exists_setPt y
  have : (fun g => ((prod (plotkin D) (plotkin D)).sat (setPt X, setPt Y) (unionGen g) : Prop)) =
      fun g => (plotkin D).sat (setPt (X ∪ Y)) (Fr.of (PlotkinRel (Compacts D.Ω)) g) :=
    funext fun _ => propext sat_unionGen
  rw [this]
  exact validates_sat (setPt (X ∪ Y))

/-- Proposition 11.4.8: the continuous map `P_P D × P_P D → P_P D` with
`□a ↦ □a ⊗ □a` and `◇a ↦ ◇a ⊗ true ∨ true ⊗ ◇a`. -/
def IsSpectral.unionMap (hD : D.IsSpectral) : Hom (prod (plotkin D) (plotkin D)) (plotkin D) :=
  (homFrameEquiv _ _).symm (Fr.lift unionGen hD.validates_unionGen)

/-- Proposition 11.4.8: the point part of this map is `⊻`. -/
theorem IsSpectral.unionMap_pt (hD : D.IsSpectral) (X Y : {X : Set D.pt // D.IsPlotkinSet X}) :
    hD.unionMap.pt (hD.plotkinEquiv X, hD.plotkinEquiv Y) = hD.plotkinEquiv (plotkinUnion X Y) := by
  refine Eq.trans ?_ (setPt_plotkinClosure (X.1 ∪ Y.1)).symm
  refine pt_presented_ext (R := PlotkinRel (Compacts D.Ω)) fun g => ?_
  refine (hD.unionMap.sat_iff _ _).symm.trans (Iff.trans ?_ sat_unionGen)
  exact iff_of_eq (congrArg _ (Fr.lift_of unionGen hD.validates_unionGen g))

end Union

section Finite

/-! ### Examples 11.4.9 and 11.4.10 -/

theorem mem_closure_iff_of_finite {X : Set D.pt} (hX : X.Finite) {x : D.pt} :
    x ∈ closure X ↔ ∃ y ∈ X, D.Spec x y := by
  conv_lhs => rw [← Set.biUnion_of_singleton X, hX.closure_biUnion]
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun y => and_congr_right fun _ =>
    (spec_iff_specializes.trans specializes_iff_mem_closure).symm

/-- A finite set of points is a Plotkin set iff it is order-convex. -/
theorem isPlotkinSet_iff_of_finite {X : Set D.pt} (hX : X.Finite) :
    D.IsPlotkinSet X ↔ ∀ x ∈ X, ∀ z ∈ X, ∀ y, D.Spec x y → D.Spec y z → y ∈ X := by
  constructor
  · intro h x hx z hz y hxy hyz
    rw [← h.eq]
    exact ⟨⟨x, hx, hxy⟩, (mem_closure_iff_of_finite hX).2 ⟨z, hz, hyz⟩⟩
  · refine fun h => ⟨isCompactSet_of_finite hX, Set.Subset.antisymm ?_ (subset_plotkinClosure X)⟩
    rintro y ⟨⟨x, hx, hxy⟩, hy⟩
    obtain ⟨z, hz, hyz⟩ := (mem_closure_iff_of_finite hX).1 hy
    exact h x hx z hz y hxy hyz

/-- For finite sets the specialization order is the Egli-Milner preorder. -/
theorem setPt_spec_iff_of_finite [IsCoherentFrame D.Ω] {X Y : Set D.pt} (hX : X.Finite)
    (hY : Y.Finite) : (plotkin D).Spec (setPt X) (setPt Y) ↔ EgliMilnerLE X Y := by
  rw [setPt_spec_iff (isCompactSet_of_finite hX), ← (conj_subset_conj_tfae X Y).out 2 3 rfl rfl,
    and_comm]
  refine and_congr ⟨fun h x hx => ?_, fun h x hx => ?_⟩ Iff.rfl
  · exact (mem_closure_iff_of_finite hY).1 (h (subset_closure hx))
  · obtain ⟨y, hy, hxy⟩ := (mem_closure_iff_of_finite hX).1 hx
    obtain ⟨z, hz, hyz⟩ := h y hy
    exact (mem_closure_iff_of_finite hY).2 ⟨z, hz, hxy.trans hyz⟩

theorem Spec.eq_of_t2 {X : Type u} [TopologicalSpace X] [T2Space X] {x y : (ofSpace X).pt}
    (h : (ofSpace X).Spec x y) : x = y := (spec_iff_eq_of_t2 (X := X)).1 h

section Discrete

variable {X : Type u} [Finite X] [TopologicalSpace X] [DiscreteTopology X]

theorem isSpectral_discrete : (ofSpace X).IsSpectral :=
  (isStone_ofSpace_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩).toIsSpectral

/-- Example 11.4.9: in a finite discrete space every set is a Plotkin set. -/
theorem isPlotkinSet_discrete (S : Set X) : (ofSpace X).IsPlotkinSet S :=
  (isPlotkinSet_iff_of_finite (D := ofSpace X) S.toFinite).2 fun _ hx _ _ _ hxy _ =>
    hxy.eq_of_t2 ▸ hx

/-- Example 11.4.9: `⊻` is the union. -/
theorem plotkinUnion_discrete (S T : Set X) :
    (plotkinUnion (D := ofSpace X) ⟨S, isPlotkinSet_discrete S⟩ ⟨T, isPlotkinSet_discrete T⟩).1 =
      (S ∪ T : Set X) :=
  (isPlotkinSet_discrete (S ∪ T)).eq

variable [IsCoherentFrame (ofSpace X).Ω]

/-- Example 11.4.9: `pt P_P D = ℘X`. -/
noncomputable def plotkinDiscreteEquiv : Set X ≃ (plotkin (ofSpace X)).pt :=
  (Equiv.subtypeUnivEquiv (isPlotkinSet_discrete (X := X))).symm.trans
    isSpectral_discrete.plotkinEquiv

/-- Example 11.4.9: the specialization order is discrete. -/
theorem spec_plotkin_discrete_iff {S T : Set X} :
    (plotkin (ofSpace X)).Spec (plotkinDiscreteEquiv S) (plotkinDiscreteEquiv T) ↔ S = T := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
  have h : EgliMilnerLE (X := (ofSpace X).pt) S T :=
    (setPt_spec_iff_of_finite (D := ofSpace X) S.toFinite T.toFinite).1 h
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    exact hxy.eq_of_t2 ▸ hy
  · intro hx
    obtain ⟨y, hy, hxy⟩ := h.2 x hx
    exact hxy.eq_of_t2 ▸ hy

/-- Example 11.4.9: `P_P D` is discrete. -/
theorem discreteTopology_plotkin_discrete : DiscreteTopology (plotkin (ofSpace X)).pt := by
  have : Finite (plotkin (ofSpace X)).pt := .of_equiv _ plotkinDiscreteEquiv
  have : T1Space (plotkin (ofSpace X)).pt := t1Space_iff.2 fun x y => by
    obtain ⟨S, rfl⟩ := plotkinDiscreteEquiv.surjective x
    obtain ⟨T, rfl⟩ := plotkinDiscreteEquiv.surjective y
    rw [spec_plotkin_discrete_iff, plotkinDiscreteEquiv.apply_eq_iff_eq]
  infer_instance

/-- Example 11.4.9: `ΩP_P D = ℘℘X`. -/
noncomputable def plotkinDiscreteIso : (plotkin (ofSpace X)).Ω ≃o Set (Set X) :=
  let f (U : (plotkin (ofSpace X)).Ω) : Set (Set X) :=
    {S | (plotkin (ofSpace X)).sat (plotkinDiscreteEquiv S) U}
  have hf (U V) : f U ≤ f V ↔ U ≤ V :=
    ⟨fun h => isSpectral_plotkin.isSpatial.le_of_forall_sat fun z hz => by
      obtain ⟨S, rfl⟩ := plotkinDiscreteEquiv.surjective z
      exact h hz, fun h S hS =>
      show (plotkin (ofSpace X)).sat (plotkinDiscreteEquiv S) V from sat_mono h hS⟩
  have hsurj : Function.Surjective f := fun 𝒮 => by
    have := discreteTopology_plotkin_discrete (X := X)
    obtain ⟨U, hU⟩ := isOpen_discrete (plotkinDiscreteEquiv '' 𝒮)
    refine ⟨U, Set.ext fun S => ?_⟩
    exact (Set.ext_iff.1 hU _).trans (plotkinDiscreteEquiv.injective.mem_set_image)
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hsurj

end Discrete

/-- Example 11.4.10: in the three point domain `{tt, ff, ⊥}` all sets of points are Plotkin sets. By
`setPt_spec_iff_of_finite` their specialization order is the Egli-Milner preorder. -/
theorem isPlotkinSet_flat (S : Set (lift (ofSpace Bool)).pt) :
    (lift (ofSpace Bool)).IsPlotkinSet S := by
  have : Finite (lift (ofSpace Bool)).pt := inferInstanceAs (Finite (Option Bool))
  refine (isPlotkinSet_iff_of_finite S.toFinite).2 ?_
  rintro (_ | x) hx (_ | z) hz (_ | y) hxy hyz
  · exact hx
  · exact (not_spec_lift_none hyz).elim
  · exact hx
  · have := (spec_lift_some_iff.1 hyz).eq_of_t2
    exact this ▸ hz
  · exact hz
  · exact (not_spec_lift_none hyz).elim
  · exact (not_spec_lift_none hxy).elim
  · have := (spec_lift_some_iff.1 hyz).eq_of_t2
    exact this ▸ hz

end Finite

end TopSystem

end TopologyViaLogic
