module

public import TopologyViaLogic.Chapter11.Lists

/-!
# Section 11.5, third part: the power locale of sets implemented as lists

`plotkinHoare A` is the locale `P_PH A` presented by all the relations of the Plotkin power locale
except `□true = true`. By Proposition 11.5.1 there is a continuous map to it from the lists over
`A`. Its points are the Plotkin sets together with a second copy of the closed sets, and it is
spectral algebraic.
-/

@[expose] public section

open Order

universe u v w u₁ v₁

namespace TopologyViaLogic

namespace TopSystem

attribute [local instance] specPreorder

variable {A : TopSystem.{u, v}} [IsCoherentFrame A.Ω]

/-- The locale `P_PH A`. -/
def plotkinHoare (A : TopSystem.{u, v}) [IsCoherentFrame A.Ω] : TopSystem.{v, v} :=
  ofFrame (Fr (PlotkinBaseRel (Compacts A.Ω)))

/-- The generator `□a` of `P_PH A`. -/
def phBox (a : Compacts A.Ω) : (plotkinHoare A).Ω :=
  Fr.of (PlotkinBaseRel (Compacts A.Ω)) (.inl a)

/-- The generator `◇a` of `P_PH A`. -/
def phDia (a : Compacts A.Ω) : (plotkinHoare A).Ω :=
  Fr.of (PlotkinBaseRel (Compacts A.Ω)) (.inr a)

theorem plotkinModel_plotkinHoare : PlotkinModel (phBox (A := A)) phDia :=
  validates_plotkinBaseRel_iff.1 (Fr.validates_of (R := PlotkinBaseRel (Compacts A.Ω)))

theorem isSpectral_plotkinHoare : (plotkinHoare A).IsSpectral :=
  ⟨isLocalic_ofFrame _, isCoherentRel_plotkinBaseRel.isCoherentFrame⟩

theorem spec_plotkinHoare_iff {x y : (plotkinHoare A).pt} : (plotkinHoare A).Spec x y ↔
    (∀ a, (plotkinHoare A).sat x (phBox a) → (plotkinHoare A).sat y (phBox a)) ∧
      ∀ a, (plotkinHoare A).sat x (phDia a) → (plotkinHoare A).sat y (phDia a) :=
  (spec_presented_iff (R := PlotkinBaseRel (Compacts A.Ω))).trans Sum.forall

/-- Proposition 11.5.1, as a continuous map from the lists over `A` to `P_PH A`: the set implemented
by a list. -/
def listToSet {D : TopSystem.{u₁, v₁}} (h : Homeo D (listFunctor A D)) : Hom D (plotkinHoare A) :=
  (homFrameEquiv _ _).symm (Fr.lift
    (Sum.elim (fun a : Compacts A.Ω => listBox h a.1) fun a => listDia h a.1)
    (validates_plotkinBaseRel_iff.2
      { box_inf := fun a b => (plotkinModel_list h).box_inf a.1 b.1
        dia_bot := (plotkinModel_list h).dia_bot
        dia_sup := fun a b => (plotkinModel_list h).dia_sup a.1 b.1
        box_sup := fun a b => (plotkinModel_list h).box_sup a.1 b.1
        box_dia := fun a b => (plotkinModel_list h).box_dia a.1 b.1 }))

section Points

/-- A set of points as a point of `P_PH A`; for Plotkin sets this is the first copy. -/
def phPlotkin (X : Set A.pt) : (plotkinHoare A).pt :=
  ptOfModel (Sum.elim (fun a : Compacts A.Ω => ∀ x ∈ X, A.sat x a.1)
    fun a : Compacts A.Ω => ∃ x ∈ X, A.sat x a.1)
    (validates_plotkinBaseRel_iff.2 (plotkinModel_set X))

theorem plotkinModel_closed (X : Set A.pt) :
    PlotkinModel (fun _ : Compacts A.Ω => False)
      (fun a : Compacts A.Ω => ∃ x ∈ X, A.sat x a.1) where
  box_inf _ _ := (and_false _).symm
  dia_bot := (plotkinModel_set X).dia_bot
  dia_sup := (plotkinModel_set X).dia_sup
  box_sup _ _ := False.elim
  box_dia _ _ := fun h => h.1.elim

/-- A set of points as a point of `P_PH A` that satisfies no `□a`; for closed sets this is the
second copy. -/
def phClosed (X : Set A.pt) : (plotkinHoare A).pt :=
  ptOfModel (Sum.elim (fun _ : Compacts A.Ω => False)
    fun a : Compacts A.Ω => ∃ x ∈ X, A.sat x a.1)
    (validates_plotkinBaseRel_iff.2 (plotkinModel_closed X))

variable {X Y : Set A.pt} {a : Compacts A.Ω}

@[simp] theorem sat_phPlotkin_box :
    (plotkinHoare A).sat (phPlotkin X) (phBox a) ↔ ∀ x ∈ X, A.sat x a.1 :=
  sat_ptOfModel (R := PlotkinBaseRel (Compacts A.Ω)) (g := .inl a)

@[simp] theorem sat_phPlotkin_dia :
    (plotkinHoare A).sat (phPlotkin X) (phDia a) ↔ ∃ x ∈ X, A.sat x a.1 :=
  sat_ptOfModel (R := PlotkinBaseRel (Compacts A.Ω)) (g := .inr a)

@[simp] theorem not_sat_phClosed_box : ¬ (plotkinHoare A).sat (phClosed X) (phBox a) :=
  (sat_ptOfModel (R := PlotkinBaseRel (Compacts A.Ω)) (g := .inl a)).1

@[simp] theorem sat_phClosed_dia :
    (plotkinHoare A).sat (phClosed X) (phDia a) ↔ ∃ x ∈ X, A.sat x a.1 :=
  sat_ptOfModel (R := PlotkinBaseRel (Compacts A.Ω)) (g := .inr a)

/-- The points satisfying `□true` are Plotkin sets, and the others are closed sets. -/
theorem IsSpectral.exists_plotkinHoare_pt (hA : A.IsSpectral) (z : (plotkinHoare A).pt) :
    (∃ X, A.IsPlotkinSet X ∧ phPlotkin X = z) ∨ ∃ X, IsClosed X ∧ phClosed X = z := by
  have h := validates_plotkinBaseRel_iff.1 (validates_sat z)
  by_cases top : (plotkinHoare A).sat z (phBox ⊤)
  · obtain ⟨X, hX, h1, h2⟩ := hA.exists_isPlotkinSet h top
    exact .inl ⟨X, hX, pt_presented_ext (R := PlotkinBaseRel (Compacts A.Ω)) (Sum.forall.2
      ⟨fun a => sat_phPlotkin_box.trans (h1 a).symm, fun a => sat_phPlotkin_dia.trans
        (h2 a).symm⟩)⟩
  · let I : Set A.Ω := Subtype.val '' {k : Compacts A.Ω | ¬ (plotkinHoare A).sat z (phDia k)}
    refine .inr ⟨(A.extent (sSup I))ᶜ, (isOpen_extent _).isClosed_compl,
      pt_presented_ext (R := PlotkinBaseRel (Compacts A.Ω)) (Sum.forall.2 ⟨fun a => ?_,
        fun a => sat_phClosed_dia.trans ⟨?_, fun ha => ?_⟩⟩)⟩
    · exact iff_of_false not_sat_phClosed_box fun ha => top (h.box_mono le_top ha)
    · rintro ⟨x, hx, hxa⟩
      by_contra ha
      exact hx ((sat_sSup _).2 ⟨_, ⟨a, ha, rfl⟩, hxa⟩)
    · by_contra! hne
      have hle : a.1 ≤ sSup I := hA.isSpatial.le_of_forall_sat fun x hx => by
        by_contra hxI
        exact hne x hxI hx
      obtain ⟨_, ⟨l, hl, rfl⟩, hal⟩ := (isCompactElement_iff_le_of_directed_sSup_le a.1).1 a.2 I
        ⟨_, ⊥, fun h' => (iff_of_eq h.dia_bot).1 h', rfl⟩ (by
          rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
          exact ⟨_, ⟨k ⊔ l, fun h' => ((iff_of_eq (h.dia_sup k l)).1 h').elim hk hl, rfl⟩,
            le_sup_left (a := k), le_sup_right (b := l)⟩) hle
      exact hl (h.dia_mono hal ha)

/-- On the Plotkin sets we have the order of the Plotkin power domain. -/
theorem phPlotkin_spec_iff (hX : A.IsCompactSet X) : (plotkinHoare A).Spec (phPlotkin X)
    (phPlotkin Y) ↔ A.saturation Y ⊆ A.saturation X ∧ closure X ⊆ closure Y := by
  rw [← setPt_spec_iff hX, spec_plotkinHoare_iff, spec_plotkin_iff]
  simp only [sat_phPlotkin_box, sat_phPlotkin_dia, sat_setPt_box, sat_setPt_dia]

/-- A closed set in the second copy is below another set iff it is contained in its closure. -/
theorem closure_subset_iff_dia : closure X ⊆ closure Y ↔
    ∀ a : Compacts A.Ω, (∃ x ∈ X, A.sat x a.1) → ∃ y ∈ Y, A.sat y a.1 := by
  constructor
  · exact fun h a ⟨x, hx, hxa⟩ => mem_closure_iff_compact.1 (h (subset_closure hx)) a hxa
  · exact fun h x hx => mem_closure_iff_compact.2 fun a ha =>
      h a (mem_closure_iff_compact.1 hx a ha)

/-- On the closed sets we have the order of the Hoare power domain. -/
theorem phClosed_spec_iff : (plotkinHoare A).Spec (phClosed X) (phClosed Y) ↔
    closure X ⊆ closure Y := by
  rw [spec_plotkinHoare_iff, closure_subset_iff_dia]
  simp

/-- Each Plotkin copy refines the corresponding closed copy. -/
theorem phClosed_spec_phPlotkin_iff : (plotkinHoare A).Spec (phClosed X) (phPlotkin Y) ↔
    closure X ⊆ closure Y := by
  rw [spec_plotkinHoare_iff, closure_subset_iff_dia]
  simp

theorem not_phPlotkin_spec_phClosed : ¬ (plotkinHoare A).Spec (phPlotkin X) (phClosed Y) :=
  fun h => not_sat_phClosed_box ((spec_plotkinHoare_iff.1 h).1 ⊤
    (sat_phPlotkin_box.2 fun _ _ => sat_top))

end Points

section Coprimes

variable (hA : A.IsSpectralAlgebraic)

/-- The compact coprimes of `P_PH A`: the opens `□(⋁P) ∧ ⋀ {◇p : p ∈ P}` and `⋀ {◇p : p ∈ P}`, where
`P` is the set of opens `↑k` for `k ∈ F`. -/
noncomputable def IsSpectralAlgebraic.phOpen :
    EgliMilnerFin (Compacts A.pt) ⊕ LowerFin (Compacts A.pt) → (plotkinHoare A).Ω
  | .inl F => phBox (hA.upFin F.set) ⊓ F.set.inf fun k => phDia (hA.copK k)
  | .inr F => F.set.inf fun k => phDia (hA.copK k)

/-- The corresponding compact points. -/
def phFin : EgliMilnerFin (Compacts A.pt) ⊕ LowerFin (Compacts A.pt) → (plotkinHoare A).pt
  | .inl F => phPlotkin (Subtype.val '' (F.set : Set (Compacts A.pt)))
  | .inr F => phClosed (Subtype.val '' (F.set : Set (Compacts A.pt)))

theorem IsSpectralAlgebraic.sat_inf_phDia_iff {F : Finset (Compacts A.pt)}
    {y : (plotkinHoare A).pt} : (plotkinHoare A).sat y (F.inf fun k => phDia (hA.copK k)) ↔
      ∀ a : Compacts A.Ω, (∃ x ∈ Subtype.val '' (F : Set (Compacts A.pt)), A.sat x a.1) →
        (plotkinHoare A).sat y (phDia a) := by
  refine sat_inf_iff.trans ⟨?_, fun h k hk => h _ ⟨_, ⟨k, hk, rfl⟩, hA.cop_le_iff.1 le_rfl⟩⟩
  rintro h a ⟨_, ⟨k, hk, rfl⟩, hka⟩
  exact sat_mono (plotkinModel_plotkinHoare.dia_mono (hA.cop_le_iff.2 hka)) (h k hk)

theorem IsSpectralAlgebraic.sat_phOpen_iff {q : EgliMilnerFin (Compacts A.pt) ⊕
    LowerFin (Compacts A.pt)} {y : (plotkinHoare A).pt} :
    (plotkinHoare A).sat y (hA.phOpen q) ↔ (plotkinHoare A).Spec (phFin q) y := by
  rw [spec_plotkinHoare_iff]
  rcases q with F | F
  · refine sat_inf.trans (and_congr ⟨fun h a ha => ?_, fun h => h _ ?_⟩
      (hA.sat_inf_phDia_iff.trans (forall_congr' fun a => imp_congr_left sat_phPlotkin_dia.symm)))
    · refine sat_mono (plotkinModel_plotkinHoare.box_mono (hA.upFin_le_iff.2 fun k hk => ?_)) h
      exact sat_phPlotkin_box.1 ha _ ⟨k, hk, rfl⟩
    · refine sat_phPlotkin_box.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hA.upFin_le_iff.1 le_rfl k hk
  · refine hA.sat_inf_phDia_iff.trans (Iff.trans ?_
      (and_iff_right fun a ha => (not_sat_phClosed_box ha).elim).symm)
    exact forall_congr' fun a => imp_congr_left sat_phClosed_dia.symm

theorem IsSpectralAlgebraic.plotkinHoare_quasicoprimes : (plotkinHoare A).IsSpectralAlgebraic ∧
    ∀ p : (plotkinHoare A).Ω, IsCompletelyCoprime p ↔ ∃ q, hA.phOpen q = p := by
  classical
  let d (F : Finset (Compacts A.pt)) : Finset (Compacts A.Ω ⊕ Compacts A.Ω) :=
    F.image fun k => .inr (hA.copK k)
  let q : EgliMilnerFin (Compacts A.pt) ⊕ LowerFin (Compacts A.pt) →
      Finset (Compacts A.Ω ⊕ Compacts A.Ω) :=
    Sum.elim (fun F => insert (.inl (hA.upFin F.set)) (d F.set)) fun F => d F.set
  let γ : Compacts A.Ω ⊕ Compacts A.Ω → (plotkinHoare A).Ω :=
    Fr.of (PlotkinBaseRel (Compacts A.Ω))
  have hq (F) : (q F).inf γ = hA.phOpen F := by
    rcases F with F | F
    · change Finset.inf (insert _ (Finset.image _ _)) _ = _
      rw [Finset.inf_insert, Finset.inf_image]
      rfl
    · change Finset.inf (Finset.image _ _) _ = _
      rw [Finset.inf_image]
      rfl
  have hm := plotkinModel_plotkinHoare (A := A)
  obtain ⟨h1, h2⟩ := (isSpectral_plotkinHoare (A := A)).localic.quasicoprimes (γ := γ)
    (isPresentedBy_of (PlotkinBaseRel (Compacts A.Ω))) isCoherentRel_plotkinBaseRel (Set.range q)
    (by
      rintro _ ⟨F, rfl⟩
      exact ⟨phFin F, fun y => (iff_of_eq (congrArg ((plotkinHoare A).sat y) (hq F))).trans
        hA.sat_phOpen_iff⟩)
    fun T => by
      refine ⟨{Q | ∃ F, q F = Q ∧ hA.phOpen F ≤ T.inf γ},
        fun _ ⟨F, h, _⟩ => ⟨F, h⟩, le_antisymm ?_ (sSup_le ?_)⟩
      · refine isSpectral_plotkinHoare.isSpatial.le_of_forall_sat fun z hz => ?_
        have hz := sat_inf_iff.1 hz
        suffices ∃ F, hA.phOpen F ≤ T.inf γ ∧ (plotkinHoare A).sat z (hA.phOpen F) by
          obtain ⟨F, hF, hzF⟩ := this
          exact (sat_sSup _).2 ⟨_, ⟨q F, ⟨F, rfl, hF⟩, rfl⟩,
            (iff_of_eq (congrArg ((plotkinHoare A).sat z) (hq F))).2 hzF⟩
        rcases hA.toIsSpectral.exists_plotkinHoare_pt z with ⟨X, _, rfl⟩ | ⟨X, _, rfl⟩
        · obtain ⟨F, h1, h2, h3, h4⟩ := hA.exists_finset_of_forall X T
            (fun a ha => sat_phPlotkin_box.1 (hz _ ha)) fun b hb => sat_phPlotkin_dia.1 (hz _ hb)
          refine ⟨.inl ⟨F⟩, Finset.le_inf ?_, sat_inf.2 ⟨sat_phPlotkin_box.2 fun x hx =>
            hA.sat_upFin.2 (h1 x hx), sat_inf_iff.2 fun k hk => sat_phPlotkin_dia.2 ?_⟩⟩
          · rintro (a | b) hg
            · exact inf_le_left.trans (hm.box_mono (h3 a hg))
            · obtain ⟨k, hk, hkb⟩ := h4 b hg
              exact inf_le_right.trans ((Finset.inf_le hk).trans (hm.dia_mono hkb))
          · obtain ⟨x, hx, hkx⟩ := h2 k hk
            exact ⟨x, hx, hA.sat_cop.2 hkx⟩
        · obtain ⟨F, _, h2, _, h4⟩ := hA.exists_finset_of_forall X T
            (fun a ha => (not_sat_phClosed_box (hz _ ha)).elim)
            fun b hb => sat_phClosed_dia.1 (hz _ hb)
          refine ⟨.inr ⟨F⟩, Finset.le_inf ?_, sat_inf_iff.2 fun k hk => sat_phClosed_dia.2 ?_⟩
          · rintro (a | b) hg
            · exact (not_sat_phClosed_box (hz _ hg)).elim
            · obtain ⟨k, hk, hkb⟩ := h4 b hg
              exact (Finset.inf_le hk).trans (hm.dia_mono hkb)
          · obtain ⟨x, hx, hkx⟩ := h2 k hk
            exact ⟨x, hx, hA.sat_cop.2 hkx⟩
      · rintro _ ⟨_, ⟨F, rfl, hF⟩, rfl⟩
        exact (hq F).trans_le hF
  refine ⟨h1, fun p => (h2 p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
    exact ⟨F, (hq F).symm⟩
  · rintro ⟨F, rfl⟩
    exact ⟨_, ⟨F, rfl⟩, hq F⟩

include hA in
/-- Section 11.5: `P_PH A` is spectral algebraic. -/
theorem IsSpectralAlgebraic.plotkinHoare : (TopSystem.plotkinHoare A).IsSpectralAlgebraic :=
  hA.plotkinHoare_quasicoprimes.1

end Coprimes

end TopSystem

end TopologyViaLogic
