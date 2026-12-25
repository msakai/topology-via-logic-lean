module

public import TopologyViaLogic.Chapter11.Hoare

/-!
# Section 11.4, first part: the Plotkin power domain

`plotkin D` is the Plotkin power locale, also called the Vietoris locale, of a spectral locale `D`.
It has generators `□a` and `◇a` for compact `a`. Its points are the Plotkin sets
(Theorem 11.4.3), it is spectral algebraic if `D` is (Theorem 11.4.4), and then its points are the
ideal completion of the finite sets of compact points of `D` with the Egli-Milner preorder
(Theorem 11.4.5).

The book assumes throughout that `D` is spectral algebraic; for Theorem 11.4.3 it suffices that `D`
is spectral.
-/

@[expose] public section

open Order

universe u v w u₁ v₁

namespace TopologyViaLogic

section Relations

variable {K : Type v} [Lattice K] [BoundedOrder K]

/-- The relations of the Plotkin power locale without `□true = true`. The generators are
`□a = inl a` and `◇a = inr a`. -/
inductive PlotkinBaseRel (K : Type v) [Lattice K] [BoundedOrder K] :
    FreeFrame (K ⊕ K) → FreeFrame (K ⊕ K) → Prop
  | box_mono (a b : K) (h : a ≤ b) : PlotkinBaseRel K (.of (.inl a)) (.of (.inl b))
  | box_inf (a b : K) : PlotkinBaseRel K (.of (.inl a) ⊓ .of (.inl b)) (.of (.inl (a ⊓ b)))
  | dia_bot : PlotkinBaseRel K (.of (.inr ⊥)) ⊥
  | dia_mono (a b : K) (h : a ≤ b) : PlotkinBaseRel K (.of (.inr a)) (.of (.inr b))
  | dia_sup (a b : K) : PlotkinBaseRel K (.of (.inr (a ⊔ b))) (.of (.inr a) ⊔ .of (.inr b))
  | box_sup (a b : K) : PlotkinBaseRel K (.of (.inl (a ⊔ b))) (.of (.inl a) ⊔ .of (.inr b))
  | box_dia (a b : K) : PlotkinBaseRel K (.of (.inl a) ⊓ .of (.inr b)) (.of (.inr (a ⊓ b)))

/-- The set of relations `R` with an additional relation `u ≤ v`. -/
inductive AddRel {G : Type w} (R : FreeFrame G → FreeFrame G → Prop) (u v : FreeFrame G) :
    FreeFrame G → FreeFrame G → Prop
  | base (a b : FreeFrame G) (h : R a b) : AddRel R u v a b
  | extra : AddRel R u v u v

theorem validates_addRel_iff {G : Type w} {R : FreeFrame G → FreeFrame G → Prop}
    {a b : FreeFrame G} {B : Type u} [Frame B] {φ : G → B} :
    Validates (AddRel R a b) φ ↔ Validates R φ ∧ FreeFrame.lift φ a ≤ FreeFrame.lift φ b := by
  refine ⟨fun h => ⟨fun a b hab => h a b (.base a b hab), h _ _ .extra⟩, ?_⟩
  rintro ⟨h, h'⟩ _ _ (⟨_, _, hab⟩ | _)
  exacts [h _ _ hab, h']

theorem IsCoherentRel.addRel {G : Type w} {R : FreeFrame G → FreeFrame G → Prop}
    (hR : IsCoherentRel R) {a b : FreeFrame G} (ha : Finitary a) (hb : Finitary b) :
    IsCoherentRel (AddRel R a b) := by
  rintro _ _ (⟨_, _, h⟩ | _)
  exacts [hR _ _ h, ⟨ha, hb⟩]

/-- Definition 11.4.1: the relations of the Plotkin power locale. -/
def PlotkinRel (K : Type v) [Lattice K] [BoundedOrder K] :
    FreeFrame (K ⊕ K) → FreeFrame (K ⊕ K) → Prop :=
  AddRel (PlotkinBaseRel K) ⊤ (.of (.inl ⊤))

theorem isCoherentRel_plotkinBaseRel : IsCoherentRel (PlotkinBaseRel K) := by
  rintro _ _ (_ | _ | _ | _ | _ | _ | _)
  exacts [⟨.of _, .of _⟩, ⟨.inf (.of _) (.of _), .of _⟩, ⟨.of _, .bot⟩, ⟨.of _, .of _⟩,
    ⟨.of _, .sup (.of _) (.of _)⟩, ⟨.of _, .sup (.of _) (.of _)⟩,
    ⟨.inf (.of _) (.of _), .of _⟩]

theorem isCoherentRel_plotkinRel : IsCoherentRel (PlotkinRel K) :=
  isCoherentRel_plotkinBaseRel.addRel .top (.of _)

/-- The relations of Definition 11.4.1 except `□true = true`, for two functions `β` (interpreting
`□`) and `δ` (interpreting `◇`). -/
structure PlotkinModel {B : Type w} [Frame B] (β δ : K → B) : Prop where
  box_inf : ∀ a b, β (a ⊓ b) = β a ⊓ β b
  dia_bot : δ ⊥ = ⊥
  dia_sup : ∀ a b, δ (a ⊔ b) = δ a ⊔ δ b
  box_sup : ∀ a b, β (a ⊔ b) ≤ β a ⊔ δ b
  box_dia : ∀ a b, β a ⊓ δ b ≤ δ (a ⊓ b)

namespace PlotkinModel

variable {B : Type w} [Frame B] {β δ : K → B} (h : PlotkinModel β δ)

include h

theorem box_mono {a b : K} (hab : a ≤ b) : β a ≤ β b :=
  inf_eq_left.1 ((h.box_inf a b).symm.trans (by rw [inf_eq_left.2 hab]))

theorem dia_mono {a b : K} (hab : a ≤ b) : δ a ≤ δ b :=
  sup_eq_right.1 ((h.dia_sup a b).symm.trans (by rw [sup_eq_right.2 hab]))

end PlotkinModel

theorem validates_plotkinBaseRel_iff {B : Type w} [Frame B] {φ : K ⊕ K → B} :
    Validates (PlotkinBaseRel K) φ ↔
      PlotkinModel (fun a => φ (.inl a)) (fun a => φ (.inr a)) := by
  constructor
  · intro h
    have m1 {a b : K} (hab : a ≤ b) : φ (.inl a) ≤ φ (.inl b) := by
      simpa using h _ _ (.box_mono a b hab)
    have m2 {a b : K} (hab : a ≤ b) : φ (.inr a) ≤ φ (.inr b) := by
      simpa using h _ _ (.dia_mono a b hab)
    exact
      { box_inf := fun a b => le_antisymm (le_inf (m1 inf_le_left) (m1 inf_le_right))
          (by simpa using h _ _ (.box_inf a b))
        dia_bot := le_bot_iff.1 (by simpa using h _ _ .dia_bot)
        dia_sup := fun a b => le_antisymm (by simpa using h _ _ (.dia_sup a b))
          (sup_le (m2 le_sup_left) (m2 le_sup_right))
        box_sup := fun a b => by simpa using h _ _ (.box_sup a b)
        box_dia := fun a b => by simpa using h _ _ (.box_dia a b) }
  · rintro h _ _ (⟨a, b, hab⟩ | ⟨a, b⟩ | _ | ⟨a, b, hab⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · simpa using h.box_mono hab
    · simpa using (h.box_inf a b).ge
    · simpa using h.dia_bot
    · simpa using h.dia_mono hab
    · simpa using (h.dia_sup a b).le
    · simpa using h.box_sup a b
    · simpa using h.box_dia a b

theorem validates_plotkinRel_iff {B : Type w} [Frame B] {φ : K ⊕ K → B} :
    Validates (PlotkinRel K) φ ↔
      PlotkinModel (fun a => φ (.inl a)) (fun a => φ (.inr a)) ∧ φ (.inl ⊤) = ⊤ := by
  rw [PlotkinRel, validates_addRel_iff, validates_plotkinBaseRel_iff, map_top,
    FreeFrame.lift_of, top_le_iff]

end Relations

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}}

section PlotkinSets

/-- Definition 11.4.2: Plotkin sets of points. -/
structure IsPlotkinSet (D : TopSystem.{u, v}) (X : Set D.pt) : Prop where
  compact : D.IsCompactSet X
  eq : D.saturation X ∩ closure X = X

/-- The Plotkin closure `↑X ∩ Cl(X)` of a set of points. -/
def plotkinClosure (D : TopSystem.{u, v}) (X : Set D.pt) : Set D.pt := D.saturation X ∩ closure X

theorem mem_closure_iff_sat {X : Set D.pt} {x : D.pt} :
    x ∈ closure X ↔ ∀ a : D.Ω, D.sat x a → ∃ y ∈ X, D.sat y a := by
  rw [mem_closure_iff]
  constructor
  · intro h a ha
    obtain ⟨y, hy, hyX⟩ := h (D.extent a) (isOpen_extent a) ha
    exact ⟨y, hyX, hy⟩
  · rintro h _ ⟨a, rfl⟩ ha
    obtain ⟨y, hyX, hy⟩ := h a ha
    exact ⟨y, hy, hyX⟩

theorem subset_plotkinClosure (X : Set D.pt) : X ⊆ D.plotkinClosure X := fun _ hx =>
  ⟨subset_saturation X hx, subset_closure hx⟩

theorem plotkinClosure_mono {X Y : Set D.pt} (h : X ⊆ Y) :
    D.plotkinClosure X ⊆ D.plotkinClosure Y := fun _ hz =>
  ⟨let ⟨x, hx, hxz⟩ := hz.1; ⟨x, h hx, hxz⟩, closure_mono h hz.2⟩

theorem saturation_plotkinClosure (X : Set D.pt) :
    D.saturation (D.plotkinClosure X) = D.saturation X := by
  refine Set.Subset.antisymm ?_ fun z ⟨x, hx, hxz⟩ => ⟨x, subset_plotkinClosure X hx, hxz⟩
  rintro z ⟨y, ⟨⟨x, hx, hxy⟩, _⟩, hyz⟩
  exact ⟨x, hx, hxy.trans hyz⟩

theorem closure_plotkinClosure (X : Set D.pt) : closure (D.plotkinClosure X) = closure X :=
  Set.Subset.antisymm (closure_minimal Set.inter_subset_right isClosed_closure)
    (closure_mono (subset_plotkinClosure X))

/-- An open contains the Plotkin closure of `X` iff it contains `X`. -/
theorem plotkinClosure_forall_iff {X : Set D.pt} {a : D.Ω} :
    (∀ x ∈ D.plotkinClosure X, D.sat x a) ↔ ∀ x ∈ X, D.sat x a :=
  ⟨fun h x hx => h x (subset_plotkinClosure X hx), fun h _ hy =>
    let ⟨x, hx, hxy⟩ := hy.1; hxy a (h x hx)⟩

/-- An open meets the Plotkin closure of `X` iff it meets `X`. -/
theorem plotkinClosure_exists_iff {X : Set D.pt} {a : D.Ω} :
    (∃ x ∈ D.plotkinClosure X, D.sat x a) ↔ ∃ x ∈ X, D.sat x a :=
  ⟨fun ⟨_, hy, hya⟩ => mem_closure_iff_sat.1 hy.2 a hya, fun ⟨x, hx, hxa⟩ =>
    ⟨x, subset_plotkinClosure X hx, hxa⟩⟩

/-- The Plotkin closure of a compact set is a Plotkin set. -/
theorem IsCompactSet.isPlotkinSet {X : Set D.pt} (hX : D.IsCompactSet X) :
    D.IsPlotkinSet (D.plotkinClosure X) where
  compact := by
    have : D.conj (D.plotkinClosure X) = D.conj X := Set.ext fun _ => plotkinClosure_forall_iff
    rw [IsCompactSet, this]
    exact hX
  eq := by rw [saturation_plotkinClosure, closure_plotkinClosure]; rfl

variable [IsCoherentFrame D.Ω]

/-- For the closure it suffices to look at compact opens. -/
theorem mem_closure_iff_compact {X : Set D.pt} {x : D.pt} :
    x ∈ closure X ↔ ∀ a : Compacts D.Ω, D.sat x a.1 → ∃ y ∈ X, D.sat y a.1 := by
  rw [mem_closure_iff_sat]
  refine ⟨fun h a => h a.1, fun h a ha => ?_⟩
  rw [← IsCoherentFrame.sSup_compactsBelow a, sat_sSup] at ha
  obtain ⟨k, hk, hx⟩ := ha
  obtain ⟨y, hy, hyk⟩ := h ⟨k, hk.1⟩ hx
  exact ⟨y, hy, sat_mono hk.2 hyk⟩

/-- Every set of points gives a model of the relations. -/
theorem plotkinModel_set (X : Set D.pt) :
    PlotkinModel (fun a : Compacts D.Ω => ∀ x ∈ X, D.sat x a.1)
      (fun a : Compacts D.Ω => ∃ x ∈ X, D.sat x a.1) where
  box_inf a b := propext ⟨fun h => ⟨fun x hx => (sat_inf.1 (h x hx)).1, fun x hx =>
    (sat_inf.1 (h x hx)).2⟩, fun h x hx => sat_inf.2 ⟨h.1 x hx, h.2 x hx⟩⟩
  dia_bot := eq_false fun ⟨_, _, h⟩ => not_sat_bot h
  dia_sup a b := by
    have key (x : D.pt) : D.sat x (a ⊔ b).1 ↔ D.sat x a.1 ∨ D.sat x b.1 :=
      iff_of_eq (map_sup (D.sat x) a.1 b.1)
    refine propext ⟨fun ⟨x, hx, h⟩ => ((key x).1 h).imp (⟨x, hx, ·⟩) (⟨x, hx, ·⟩), ?_⟩
    rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    exacts [⟨x, hx, (key x).2 (.inl h)⟩, ⟨x, hx, (key x).2 (.inr h)⟩]
  box_sup a b h := by
    by_cases hb : ∃ x ∈ X, D.sat x b.1
    · exact .inr hb
    · push Not at hb
      exact .inl fun x hx => ((iff_of_eq (map_sup (D.sat x) a.1 b.1)).1 (h x hx)).resolve_right
        (hb x hx)
  box_dia a b := fun ⟨ha, x, hx, hb⟩ => ⟨x, hx, sat_inf.2 ⟨ha x hx, hb⟩⟩

/-- The heart of Theorem 11.4.3: every model of the relations in `2` is given by a Plotkin set. -/
theorem IsSpectral.exists_isPlotkinSet (hD : D.IsSpectral) {β δ : Compacts D.Ω → Prop}
    (h : PlotkinModel β δ) (top : β ⊤) : ∃ X, D.IsPlotkinSet X ∧
      (∀ a, β a ↔ ∀ x ∈ X, D.sat x a.1) ∧ ∀ a, δ a ↔ ∃ x ∈ X, D.sat x a.1 := by
  -- `C` is the compact saturated set and `fᶜ` the closed set
  have hG : IsScottOpenFilter {b : D.Ω | ∃ k : Compacts D.Ω, β k ∧ k.1 ≤ b} :=
    isScottOpenFilter_of_compacts ⟨⊤, top⟩ fun a b ha hb =>
      ⟨a ⊓ b, (iff_of_eq (h.box_inf a b)).2 ⟨ha, hb⟩, le_rfl⟩
  set C := D.pointsOf {b : D.Ω | ∃ k : Compacts D.Ω, β k ∧ k.1 ≤ b} with hCdef
  have hC : D.conj C = {b : D.Ω | ∃ k : Compacts D.Ω, β k ∧ k.1 ≤ b} :=
    hD.localic.conj_pointsOf hG
  let I : Set D.Ω := Subtype.val '' {k : Compacts D.Ω | ¬ δ k}
  have hIne : I.Nonempty := ⟨_, ⊥, fun h' => (iff_of_eq h.dia_bot).1 h', rfl⟩
  have hId : DirectedOn (· ≤ ·) I := by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    exact ⟨_, ⟨k ⊔ l, fun h' => ((iff_of_eq (h.dia_sup k l)).1 h').elim hk hl, rfl⟩,
      le_sup_left (a := k), le_sup_right (b := l)⟩
  have hf (k : Compacts D.Ω) (hk : k.1 ≤ sSup I) : ¬ δ k := by
    obtain ⟨_, ⟨l, hl, rfl⟩, hkl⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le k.1).1 k.2 I hIne hId hk
    exact fun hk' => hl (h.dia_mono hkl hk')
  let X := C ∩ (D.extent (sSup I))ᶜ
  have hclosed : IsClosed (D.extent (sSup I))ᶜ := (isOpen_extent _).isClosed_compl
  have hbox (a : Compacts D.Ω) : β a ↔ ∀ x ∈ X, D.sat x a.1 := by
    refine ⟨fun ha x hx => hx.1 a.1 ⟨a, ha, le_rfl⟩, fun ha => ?_⟩
    have hmem : a.1 ⊔ sSup I ∈ D.conj C := fun x hx => by
      by_cases hxf : D.sat x (sSup I)
      · exact sat_mono le_sup_right hxf
      · exact sat_mono le_sup_left (ha x ⟨hx, hxf⟩)
    rw [hC] at hmem
    obtain ⟨k, hk, hka⟩ := hmem
    have hle : a.1 ⊔ sSup I ≤ sSup ((a.1 ⊔ ·) '' I) := by
      refine sup_le ?_ (sSup_le fun b hb => le_sup_right.trans (le_sSup ⟨b, hb, rfl⟩))
      obtain ⟨b, hb⟩ := hIne
      exact le_sup_left.trans (le_sSup ⟨b, hb, rfl⟩)
    -- by compactness only one member of `I` is needed
    obtain ⟨_, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, hkl⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le k.1).1 k.2 ((a.1 ⊔ ·) '' I) (hIne.image _)
        (hId.image_of_monotone fun _ _ h => sup_le_sup_left h _) (hka.trans hle)
    exact (h.box_sup a l (h.box_mono hkl hk)).resolve_right hl
  have hdia (a : Compacts D.Ω) : δ a ↔ ∃ x ∈ X, D.sat x a.1 := by
    constructor
    · intro ha
      have hF : IsScottOpenFilter {d : D.Ω | ∃ e : Compacts D.Ω, (∃ c, β c ∧ c ⊓ a = e) ∧
          e.1 ≤ d} := by
        refine isScottOpenFilter_of_compacts ⟨_, ⊤, top, rfl⟩ ?_
        rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
        exact ⟨_, ⟨c ⊓ d, (iff_of_eq (h.box_inf c d)).2 ⟨hc, hd⟩, rfl⟩,
          le_inf (inf_le_inf_right a.1 (inf_le_left (a := c.1) (b := d.1)))
            (inf_le_inf_right a.1 (inf_le_right (a := c.1) (b := d.1)))⟩
      have hfF : sSup I ∉ {d : D.Ω | ∃ e : Compacts D.Ω, (∃ c, β c ∧ c ⊓ a = e) ∧ e.1 ≤ d} := by
        rintro ⟨_, ⟨c, hc, rfl⟩, hle⟩
        exact hf _ hle (h.box_dia c a ⟨hc, ha⟩)
      rw [← hD.localic.conj_pointsOf hF] at hfF
      simp only [mem_conj, not_forall] at hfF
      obtain ⟨x, hx, hxf⟩ := hfF
      refine ⟨x, ⟨?_, hxf⟩, hx _ ⟨_, ⟨⊤, top, rfl⟩, inf_le_right⟩⟩
      rintro b ⟨k, hk, hkb⟩
      exact hx b ⟨_, ⟨k, hk, rfl⟩, (inf_le_left (a := k.1) (b := a.1)).trans hkb⟩
    · rintro ⟨x, hx, hxa⟩
      by_contra ha
      exact hx.2 ((sat_sSup _).2 ⟨_, ⟨a, ha, rfl⟩, hxa⟩)
  refine ⟨X, ⟨?_, Set.Subset.antisymm ?_ (subset_plotkinClosure X)⟩, hbox, hdia⟩
  · rw [isCompactSet_iff_isCompact]
    refine IsCompact.inter_right (isCompactSet_iff_isCompact.1 ?_) hclosed
    exact hD.localic.isCompactSet_pointsOf hG
  · rintro z ⟨⟨x, hx, hxz⟩, hz⟩
    exact ⟨fun b hb => hxz b (hx.1 b hb), closure_minimal Set.inter_subset_right hclosed hz⟩

end PlotkinSets

section Points

variable [IsCoherentFrame D.Ω]

/-- Definition 11.4.1: the Plotkin power locale of a spectral locale. -/
def plotkin (D : TopSystem.{u, v}) [IsCoherentFrame D.Ω] : TopSystem.{v, v} :=
  ofFrame (Fr (PlotkinRel (Compacts D.Ω)))

/-- The generator `□a` of the Plotkin power locale. -/
def plotkinBox (a : Compacts D.Ω) : (plotkin D).Ω := Fr.of (PlotkinRel (Compacts D.Ω)) (.inl a)

/-- The generator `◇a` of the Plotkin power locale. -/
def plotkinDia (a : Compacts D.Ω) : (plotkin D).Ω := Fr.of (PlotkinRel (Compacts D.Ω)) (.inr a)

theorem plotkinModel_plotkin :
    PlotkinModel (plotkinBox (D := D)) plotkinDia ∧ plotkinBox (D := D) ⊤ = ⊤ :=
  validates_plotkinRel_iff.1 (Fr.validates_of (R := PlotkinRel (Compacts D.Ω)))

theorem isSpectral_plotkin : (plotkin D).IsSpectral :=
  ⟨isLocalic_ofFrame _, isCoherentRel_plotkinRel.isCoherentFrame⟩

theorem spec_plotkin_iff {x y : (plotkin D).pt} : (plotkin D).Spec x y ↔
    (∀ a, (plotkin D).sat x (plotkinBox a) → (plotkin D).sat y (plotkinBox a)) ∧
      ∀ a, (plotkin D).sat x (plotkinDia a) → (plotkin D).sat y (plotkinDia a) :=
  (spec_presented_iff (R := PlotkinRel (Compacts D.Ω))).trans Sum.forall

/-- The point of `P_P D` given by a set of points of `D`. -/
def setPt (X : Set D.pt) : (plotkin D).pt :=
  ptOfModel (Sum.elim (fun a : Compacts D.Ω => ∀ x ∈ X, D.sat x a.1)
    fun a : Compacts D.Ω => ∃ x ∈ X, D.sat x a.1)
    (validates_plotkinRel_iff.2 ⟨plotkinModel_set X, eq_true fun _ _ => sat_top⟩)

/-- Theorem 11.4.3: `X ⊨ □a` iff `X ⊆ a`. -/
@[simp] theorem sat_setPt_box {X : Set D.pt} {a : Compacts D.Ω} :
    (plotkin D).sat (setPt X) (plotkinBox a) ↔ ∀ x ∈ X, D.sat x a.1 :=
  sat_ptOfModel (R := PlotkinRel (Compacts D.Ω)) (g := .inl a)

/-- Theorem 11.4.3: `X ⊨ ◇a` iff `X` meets `a`. -/
@[simp] theorem sat_setPt_dia {X : Set D.pt} {a : Compacts D.Ω} :
    (plotkin D).sat (setPt X) (plotkinDia a) ↔ ∃ x ∈ X, D.sat x a.1 :=
  sat_ptOfModel (R := PlotkinRel (Compacts D.Ω)) (g := .inr a)

/-- Theorem 11.4.3, the specialization order: `X ⊑ Y` iff `↑X ⊇ ↑Y` and `Cl(X) ⊆ Cl(Y)`. Only
compactness of `X` is needed. -/
theorem setPt_spec_iff {X Y : Set D.pt} (hX : D.IsCompactSet X) :
    (plotkin D).Spec (setPt X) (setPt Y) ↔
      D.saturation Y ⊆ D.saturation X ∧ closure X ⊆ closure Y := by
  rw [spec_plotkin_iff, ← ((conj_subset_conj_tfae X Y).out 1 3 :)]
  simp only [sat_setPt_box, sat_setPt_dia]
  refine and_congr ⟨fun h b hb => ?_, fun h a ha => h ha⟩ ⟨fun h x hx => ?_, fun h a => ?_⟩
  · obtain ⟨k, hkb, hk⟩ := IsScottOpenFilter.exists_compact hX hb
    exact fun y hy => sat_mono hkb (h k hk y hy)
  · exact mem_closure_iff_compact.2 fun a ha => h a (mem_closure_iff_compact.1 hx a ha)
  · exact fun ⟨x, hx, hxa⟩ => mem_closure_iff_compact.1 (h (subset_closure hx)) a hxa

theorem setPt_plotkinClosure (X : Set D.pt) : setPt (D.plotkinClosure X) = setPt X :=
  pt_presented_ext (R := PlotkinRel (Compacts D.Ω)) (Sum.forall.2
    ⟨fun _ => sat_setPt_box.trans (plotkinClosure_forall_iff.trans sat_setPt_box.symm),
      fun _ => sat_setPt_dia.trans (plotkinClosure_exists_iff.trans sat_setPt_dia.symm)⟩)

theorem IsPlotkinSet.eq_of_setPt_eq {X Y : Set D.pt} (hX : D.IsPlotkinSet X)
    (hY : D.IsPlotkinSet Y) (h : setPt X = setPt Y) : X = Y := by
  have h1 := (setPt_spec_iff hX.compact).1 fun _ ha => h ▸ ha
  have h2 := (setPt_spec_iff hY.compact).1 fun _ ha => h ▸ ha
  rw [← hX.eq, ← hY.eq, h1.1.antisymm h2.1, h1.2.antisymm h2.2]

theorem IsSpectral.exists_setPt (hD : D.IsSpectral) (z : (plotkin D).pt) :
    ∃ X, D.IsPlotkinSet X ∧ setPt X = z := by
  obtain ⟨h, top⟩ := validates_plotkinRel_iff.1 (validates_sat z)
  obtain ⟨X, hX, h1, h2⟩ := hD.exists_isPlotkinSet h ((iff_of_eq top).2 trivial)
  exact ⟨X, hX, pt_presented_ext (R := PlotkinRel (Compacts D.Ω)) (Sum.forall.2
    ⟨fun a => sat_setPt_box.trans (h1 a).symm, fun a => sat_setPt_dia.trans (h2 a).symm⟩)⟩

/-- Theorem 11.4.3: the points of the Plotkin power locale are the Plotkin sets. -/
noncomputable def IsSpectral.plotkinEquiv (hD : D.IsSpectral) :
    {X : Set D.pt // D.IsPlotkinSet X} ≃ (plotkin D).pt :=
  .ofBijective (fun X => setPt X.1)
    ⟨fun X Y h => Subtype.ext (X.2.eq_of_setPt_eq Y.2 h), fun z =>
      let ⟨X, hX, h⟩ := hD.exists_setPt z; ⟨⟨X, hX⟩, h⟩⟩

theorem IsSpectral.plotkinEquiv_apply (hD : D.IsSpectral) (X : {X : Set D.pt // D.IsPlotkinSet X}) :
    hD.plotkinEquiv X = setPt X.1 := rfl

end Points

section Coprimes

variable (hD : D.IsSpectralAlgebraic) [IsCoherentFrame D.Ω]

/-- The compact coprime open `□(⋁P) ∧ ⋀ {◇p : p ∈ P}` of Theorem 11.4.4, where `P` is the set of
opens `↑k` for `k ∈ F`. -/
noncomputable def IsSpectralAlgebraic.plotkinOpen (F : EgliMilnerFin (Compacts D.pt)) :
    (plotkin D).Ω := plotkinBox (hD.upFin F.set) ⊓ F.set.inf fun k => plotkinDia (hD.copK k)

/-- The point of `P_P D` given by a finite set of compact points of `D`. -/
def plotkinFin (F : EgliMilnerFin (Compacts D.pt)) : (plotkin D).pt :=
  setPt (Subtype.val '' (F.set : Set (Compacts D.pt)))

theorem IsSpectralAlgebraic.sat_plotkinOpen {F : EgliMilnerFin (Compacts D.pt)}
    {y : (plotkin D).pt} : (plotkin D).sat y (hD.plotkinOpen F) ↔
      (plotkin D).sat y (plotkinBox (hD.upFin F.set)) ∧
        ∀ k ∈ F.set, (plotkin D).sat y (plotkinDia (hD.copK k)) :=
  sat_inf.trans (and_congr_right fun _ => sat_inf_iff)

/-- The extent of `□(⋁P) ∧ ⋀ {◇p : p ∈ P}` is `↑F`. -/
theorem IsSpectralAlgebraic.sat_plotkinOpen_iff {F : EgliMilnerFin (Compacts D.pt)}
    {y : (plotkin D).pt} : (plotkin D).sat y (hD.plotkinOpen F) ↔
      (plotkin D).Spec (plotkinFin F) y := by
  have hm := (plotkinModel_plotkin (D := D)).1
  rw [hD.sat_plotkinOpen, spec_plotkin_iff]
  refine and_congr ⟨fun h a ha => ?_, fun h => h _ (sat_setPt_box.2 ?_)⟩
    ⟨fun h a ha => ?_, fun h k hk => h _ (sat_setPt_dia.2 ⟨_, ⟨k, hk, rfl⟩, ?_⟩)⟩
  · refine sat_mono (hm.box_mono (hD.upFin_le_iff.2 fun k hk => ?_)) h
    exact sat_setPt_box.1 ha _ ⟨k, hk, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hD.upFin_le_iff.1 le_rfl k hk
  · obtain ⟨_, ⟨k, hk, rfl⟩, hka⟩ := sat_setPt_dia.1 ha
    exact sat_mono (hm.dia_mono (hD.cop_le_iff.2 hka)) (h k hk)
  · exact hD.cop_le_iff.1 le_rfl

/-- The semantic form of the reductions in the proof of Theorem 11.4.4: if a set `X` satisfies a
finite meet of generators, then it satisfies one of the opens `□(⋁P) ∧ ⋀ {◇p : p ∈ P}` that imply
this meet. -/
theorem IsSpectralAlgebraic.exists_finset_of_forall (X : Set D.pt)
    (T : Finset (Compacts D.Ω ⊕ Compacts D.Ω)) (h1 : ∀ a, .inl a ∈ T → ∀ x ∈ X, D.sat x a.1)
    (h2 : ∀ b, .inr b ∈ T → ∃ x ∈ X, D.sat x b.1) : ∃ F : Finset (Compacts D.pt),
      (∀ x ∈ X, ∃ k ∈ F, k.1 ≤ x) ∧ (∀ k ∈ F, ∃ x ∈ X, k.1 ≤ x) ∧
      (∀ a, .inl a ∈ T → hD.upFin F ≤ a) ∧ ∀ b, .inr b ∈ T → ∃ k ∈ F, hD.copK k ≤ b := by
  classical
  let a : Compacts D.Ω := T.inf (Sum.elim id fun _ => ⊤)
  have ha (x) (hx : x ∈ X) : D.sat x a.1 := by
    have : a.1 = T.inf fun g => (Sum.elim id (fun _ => ⊤) g : Compacts D.Ω).1 :=
      Compacts.val_finsetInf _ _
    rw [this, sat_inf_iff]
    rintro (b | b) hb
    exacts [h1 b hb x hx, sat_top]
  obtain ⟨P, hP⟩ := hD.exists_upFin a
  have H (g : Compacts D.Ω ⊕ Compacts D.Ω) : ∃ F : Finset (Compacts D.pt), g ∈ T →
      (∀ k ∈ F, D.sat k.1 a.1 ∧ ∃ x ∈ X, k.1 ≤ x) ∧ ∀ b, g = .inr b → ∃ k ∈ F, hD.copK k ≤ b := by
    by_cases hg : ∃ b, g = .inr b ∧ .inr b ∈ T
    · obtain ⟨b, rfl, hb⟩ := hg
      obtain ⟨x, hx, hxb⟩ := h2 b hb
      obtain ⟨p, hp, hpab, hxp⟩ := hD.sat_iff.1 (sat_inf.2 ⟨ha x hx, hxb⟩)
      obtain ⟨k, rfl⟩ := hD.exists_cop hp
      refine ⟨{k}, fun _ => ⟨fun l hl => ?_, ?_⟩⟩
      · rw [Finset.mem_singleton.1 hl]
        exact ⟨hD.cop_le_iff.1 (hpab.trans inf_le_left), x, hx, hD.sat_cop.1 hxp⟩
      · rintro _ ⟨⟩
        exact ⟨k, Finset.mem_singleton_self k, hpab.trans inf_le_right⟩
    · refine ⟨∅, fun hgT => ⟨by simp, ?_⟩⟩
      rintro b rfl
      exact (hg ⟨b, rfl, hgT⟩).elim
  choose Q hQ using H
  have hmem (k) : k ∈ P.filter (fun k => ∃ x ∈ X, k.1 ≤ x) ∪ T.biUnion Q →
      D.sat k.1 a.1 ∧ ∃ x ∈ X, k.1 ≤ x := by
    intro hk
    rcases Finset.mem_union.1 hk with hk | hk
    · obtain ⟨hk, h⟩ := Finset.mem_filter.1 hk
      exact ⟨hP ▸ hD.sat_upFin.2 ⟨k, hk, le_refl k.1⟩, h⟩
    · obtain ⟨g, hg, hk⟩ := Finset.mem_biUnion.1 hk
      exact (hQ g hg).1 k hk
  refine ⟨_, fun x hx => ?_, fun k hk => (hmem k hk).2, fun b hb => ?_, fun b hb => ?_⟩
  · have := ha x hx
    rw [← hP, hD.sat_upFin] at this
    obtain ⟨k, hk, hkx⟩ := this
    exact ⟨k, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, x, hx, hkx⟩), hkx⟩
  · refine (hD.upFin_le_iff (a := a.1)).2 (fun k hk => (hmem k hk).1) |>.trans ?_
    exact Finset.inf_le (f := Sum.elim id fun _ => (⊤ : Compacts D.Ω)) hb
  · obtain ⟨k, hk, hkb⟩ := (hQ _ hb).2 b rfl
    exact ⟨k, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hb, hk⟩), hkb⟩

theorem IsSpectralAlgebraic.plotkin_quasicoprimes : (plotkin D).IsSpectralAlgebraic ∧
    ∀ p : (plotkin D).Ω, IsCompletelyCoprime p ↔ ∃ F, hD.plotkinOpen F = p := by
  classical
  let q (F : EgliMilnerFin (Compacts D.pt)) : Finset (Compacts D.Ω ⊕ Compacts D.Ω) :=
    insert (.inl (hD.upFin F.set)) (F.set.image fun k => .inr (hD.copK k))
  let γ : Compacts D.Ω ⊕ Compacts D.Ω → (plotkin D).Ω := Fr.of (PlotkinRel (Compacts D.Ω))
  have hq (F) : (q F).inf γ = hD.plotkinOpen F := by
    change Finset.inf (insert _ (Finset.image _ _)) _ = _
    rw [Finset.inf_insert, Finset.inf_image]
    rfl
  have hm := (plotkinModel_plotkin (D := D)).1
  obtain ⟨h1, h2⟩ := (isSpectral_plotkin (D := D)).localic.quasicoprimes (γ := γ)
    (isPresentedBy_of (PlotkinRel (Compacts D.Ω))) isCoherentRel_plotkinRel (Set.range q)
    (by
      rintro _ ⟨F, rfl⟩
      exact ⟨plotkinFin F, fun y => (iff_of_eq (congrArg ((plotkin D).sat y) (hq F))).trans
        hD.sat_plotkinOpen_iff⟩)
    fun T => by
      refine ⟨{Q | ∃ F, q F = Q ∧ hD.plotkinOpen F ≤ T.inf γ},
        fun _ ⟨F, h, _⟩ => ⟨F, h⟩, le_antisymm ?_ (sSup_le ?_)⟩
      · refine isSpectral_plotkin.isSpatial.le_of_forall_sat fun z hz => ?_
        obtain ⟨X, hX, rfl⟩ := hD.toIsSpectral.exists_setPt z
        have hz := sat_inf_iff.1 hz
        obtain ⟨F, h1, h2, h3, h4⟩ := hD.exists_finset_of_forall X T
          (fun a ha => sat_setPt_box.1 (hz _ ha)) fun b hb => sat_setPt_dia.1 (hz _ hb)
        refine (sat_sSup _).2 ⟨_, ⟨q ⟨F⟩, ⟨⟨F⟩, rfl, Finset.le_inf ?_⟩, rfl⟩, ?_⟩
        · rintro (a | b) hg
          · exact inf_le_left.trans (hm.box_mono (h3 a hg))
          · obtain ⟨k, hk, hkb⟩ := h4 b hg
            exact inf_le_right.trans ((Finset.inf_le hk).trans (hm.dia_mono hkb))
        · refine (iff_of_eq (congrArg ((plotkin D).sat _) (hq ⟨F⟩))).2 (hD.sat_plotkinOpen.2
            ⟨sat_setPt_box.2 fun x hx => hD.sat_upFin.2 (h1 x hx), fun k hk =>
              sat_setPt_dia.2 ?_⟩)
          obtain ⟨x, hx, hkx⟩ := h2 k hk
          exact ⟨x, hx, hD.sat_cop.2 hkx⟩
      · rintro _ ⟨_, ⟨F, rfl, hF⟩, rfl⟩
        exact (hq F).trans_le hF
  refine ⟨h1, fun p => (h2 p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
    exact ⟨F, (hq F).symm⟩
  · rintro ⟨F, rfl⟩
    exact ⟨_, ⟨F, rfl⟩, hq F⟩

include hD in
/-- Theorem 11.4.4: the Plotkin power locale of a spectral algebraic locale is spectral
algebraic. -/
theorem IsSpectralAlgebraic.plotkin : (TopSystem.plotkin D).IsSpectralAlgebraic :=
  hD.plotkin_quasicoprimes.1

include hD in
/-- Theorem 11.4.4: the compact coprime opens are the opens `□(⋁P) ∧ ⋀ {◇p : p ∈ P}` for finite sets
`P` of coprimes. -/
theorem IsSpectralAlgebraic.isCompletelyCoprime_plotkin_iff {p : (TopSystem.plotkin D).Ω} :
    IsCompletelyCoprime p ↔ ∃ P : Finset (Compacts D.Ω), (∀ q ∈ P, IsCompletelyCoprime q.1) ∧
      plotkinBox (P.sup id) ⊓ P.inf plotkinDia = p := by
  classical
  rw [hD.plotkin_quasicoprimes.2]
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.set.image hD.copK, Finset.forall_mem_image.2 fun k _ =>
      hD.isCompletelyCoprime_cop k, ?_⟩
    rw [Finset.sup_image, Finset.inf_image]
    rfl
  · rintro ⟨P, hP, rfl⟩
    choose κ hκ using fun p : P => hD.exists_cop (hP p.1 p.2)
    have e : (P.attach.image κ).image hD.copK = P := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun p _ => Subtype.ext (hκ p)).trans Finset.attach_image_val
    refine ⟨⟨P.attach.image κ⟩, ?_⟩
    conv_rhs => rw [← e, Finset.sup_image, Finset.inf_image]
    rfl

end Coprimes

section Ideals

variable (hD : D.IsSpectralAlgebraic) [IsCoherentFrame D.Ω]

include hD

theorem IsSpectralAlgebraic.isCompactElement_plotkin_iff (x : (TopSystem.plotkin D).pt) :
    IsCompactElement x ↔ ∃ F, plotkinFin F = x :=
  hD.plotkin.isCompactElement_iff_of_coprimes (fun _ _ => hD.sat_plotkinOpen_iff)
    hD.plotkin_quasicoprimes.2

theorem IsSpectralAlgebraic.plotkinFin_le_iff (F G : EgliMilnerFin (Compacts D.pt)) :
    (plotkinFin F : (TopSystem.plotkin D).pt) ≤ plotkinFin G ↔ F ≤ G := by
  refine hD.sat_plotkinOpen_iff.symm.trans (hD.sat_plotkinOpen.trans (and_comm.trans ?_))
  refine and_congr (forall₂_congr fun k _ => sat_setPt_dia.trans ?_) (sat_setPt_box.trans ?_)
  · rw [Set.exists_mem_image]
    exact exists_congr fun l => and_congr_right fun _ => hD.sat_cop
  · rw [Set.forall_mem_image]
    exact forall₂_congr fun l _ => hD.sat_upFin

/-- Theorem 11.4.5: the points of `P_P D` are the ideals of the set of finite sets of compact points
of `D`, preordered by the Egli-Milner preorder. -/
noncomputable def IsSpectralAlgebraic.plotkinFinIso :
    (TopSystem.plotkin D).pt ≃o Ideal (EgliMilnerFin (Compacts D.pt)) :=
  letI := (isSpectral_plotkin (D := D)).localic.specPartialOrder
  idealIsoOfCompacts hD.plotkin.isAlgebraicDcpo_pt plotkinFin hD.plotkinFin_le_iff
    hD.isCompactElement_plotkin_iff

/-- The compact points are the equivalence classes of finite sets. -/
noncomputable def IsSpectralAlgebraic.plotkinCompactsIso :
    Antisymmetrization (EgliMilnerFin (Compacts D.pt)) (· ≤ ·) ≃o
      Compacts (TopSystem.plotkin D).pt :=
  letI := (isSpectral_plotkin (D := D)).localic.specPartialOrder
  quotientIsoCompacts plotkinFin hD.plotkinFin_le_iff hD.isCompactElement_plotkin_iff

end Ideals

end TopSystem

end TopologyViaLogic
