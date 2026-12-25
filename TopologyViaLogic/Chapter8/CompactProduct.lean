module

public import Mathlib.Topology.Compactness.LocallyCompact
public import TopologyViaLogic.Chapter6.Product
public import TopologyViaLogic.Chapter7.Scott
public import TopologyViaLogic.Chapter8.BitStreams
public import TopologyViaLogic.Chapter8.Reals

/-!
# Section 8.5: compactness and products

Where the book picks finite subfamilies step by step, we usually apply Scott openness once to a
suitable directed set. Results are stated for systems rather than spaces where possible.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁

namespace TopologyViaLogic

section ScottFilters

/-- The poset `QD` of Scott open filters of a frame, ordered by inclusion (the book's `⊑`). -/
abbrev ScottFilters (A : Type v) [Frame A] : Type v := {F : Set A // IsScottOpenFilter F}

variable {A : Type v} [Frame A]

instance : SemilatticeInf (ScottFilters A) := Subtype.semilatticeInf fun _ _ h h' => h.inter h'

instance : OrderTop (ScottFilters A) := Subtype.orderTop TopSystem.isScottOpenFilter_univ

theorem ScottFilters.mem_finsetInf {ι : Type*} (T : Finset ι) (K : ι → ScottFilters A) {c : A} :
    c ∈ (T.inf K).1 ↔ ∀ i ∈ T, c ∈ (K i).1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact iff_of_true trivial (by simp)
  | insert i T _ ih =>
    rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
    exact Iff.rfl

/-- Directed joins of Scott open filters are unions. -/
theorem ScottFilters.isLUB_iff {T : Set (ScottFilters A)} (hne : T.Nonempty)
    (hd : DirectedOn (· ≤ ·) T) {F : ScottFilters A} :
    IsLUB T F ↔ ∀ c, c ∈ F.1 ↔ ∃ K ∈ T, c ∈ K.1 := by
  have hU : IsScottOpenFilter (⋃₀ (Subtype.val '' T)) := by
    refine TopSystem.isScottOpenFilter_sUnion (hne.image _) ?_ ?_
    · rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩
      obtain ⟨M, hM, h, h'⟩ := hd K hK L hL
      exact ⟨_, ⟨M, hM, rfl⟩, h, h'⟩
    · rintro _ ⟨K, -, rfl⟩
      exact K.2
  have h : IsLUB T ⟨_, hU⟩ :=
    ⟨fun K hK c hc => ⟨_, ⟨K, hK, rfl⟩, hc⟩, fun L hL c ⟨_, ⟨K, hK, e⟩, hc⟩ =>
      hL hK (e ▸ hc : c ∈ K.1)⟩
  have key (c) : c ∈ ⋃₀ (Subtype.val '' T) ↔ ∃ K ∈ T, c ∈ K.1 := by simp
  constructor
  · intro h' c
    rw [h'.unique h]
    exact key c
  · intro h'
    have : F = ⟨_, hU⟩ := Subtype.ext (Set.ext fun c => (h' c).trans (key c).symm)
    exact this ▸ h

/-- A Scott open filter in a poset with finite meets, such as `QD`. -/
structure IsScottOpenFilterOf {P : Type u} [SemilatticeInf P] [OrderTop P] (G : Set P) : Prop
    extends IsScottOpen G where
  top_mem : ⊤ ∈ G
  inf_mem : ∀ {x y}, x ∈ G → y ∈ G → x ⊓ y ∈ G

end ScottFilters

namespace TopSystem

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

section Tychonoff

/-- The topology of extents of a topological product is the product topology. -/
theorem isOpen_prod_pt_iff {W : Set (D.pt × E.pt)} :
    IsOpen (X := (prod D E).pt) W ↔ IsOpen W := by
  constructor
  · rintro ⟨c, rfl⟩
    have e : (prod D E).extent c = ⋃ p ∈ (TensorIdeal.below c).carrier,
        D.extent p.1 ×ˢ E.extent p.2 := by
      ext ⟨x, y⟩
      refine Iff.trans (Iff.of_eq (congrArg ((prod D E).sat (x, y)) (iSup_tmul_le c).symm))
        ((prod_sat_iSup x y _ _).trans ?_)
      exact Iff.trans ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
        Set.mem_iUnion₂.symm
    exact e ▸ isOpen_biUnion fun p _ => (isOpen_extent p.1).prod (isOpen_extent p.2)
  · intro hW
    refine ⟨(⨆ p : {p : D.Ω × E.Ω // D.extent p.1 ×ˢ E.extent p.2 ⊆ W}, tmul p.1.1 p.1.2 :
      Tensor D.Ω E.Ω), Set.ext fun ⟨x, y⟩ => (prod_sat_iSup x y _ _).trans ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨p, hx, hy⟩
      exact p.2 ⟨hx, hy⟩
    · obtain ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, hx, hy, hab⟩ := isOpen_prod_iff.1 hW x y h
      exact ⟨⟨(a, b), hab⟩, hx, hy⟩

/-- Theorem 8.5.1 (binary Tychonoff), for compact sets of points of arbitrary systems. -/
theorem IsCompactSet.prod {C : Set D.pt} {K : Set E.pt} (hC : D.IsCompactSet C)
    (hK : E.IsCompactSet K) : (TopSystem.prod D E).IsCompactSet (C ×ˢ K) := by
  rw [isCompactSet_iff_isCompact] at hC hK
  refine (isCompactSet_iff_isCompact (D := TopSystem.prod D E)).2 ?_
  have : instTopologicalSpacePt (TopSystem.prod D E) = instTopologicalSpaceProd :=
    TopologicalSpace.ext (funext fun _ => propext isOpen_prod_pt_iff)
  exact (Iff.of_eq (congrArg (fun t => @IsCompact (D.pt × E.pt) t (C ×ˢ K)) this)).2 (hC.prod hK)

/-- Theorem 8.5.1 (binary Tychonoff). The spatial product of compact spaces is compact. -/
theorem isCompactSet_univ_prod {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : (ofSpace X).IsCompactSet (Set.univ : Set X))
    (hY : (ofSpace Y).IsCompactSet (Set.univ : Set Y)) :
    (ofSpace (X × Y)).IsCompactSet (Set.univ : Set (X × Y)) := by
  rw [isCompactSet_ofSpace_iff] at hX hY ⊢
  rw [← Set.univ_prod_univ]
  exact hX.prod hY

/-- Corollary 8.5.2. A subset of `ℝⁿ` is compact iff it is closed and bounded, that is,
contained in a box. -/
theorem isCompactSet_pi_real_iff {n : ℕ} {C : Set (Fin n → ℝ)} :
    (ofSpace (Fin n → ℝ)).IsCompactSet C ↔ IsClosed C ∧ ∃ x y, C ⊆ Set.Icc x y := by
  rw [isCompactSet_ofSpace_iff]
  constructor
  · intro h
    choose x hx using fun i => (h.image (continuous_apply i)).bddBelow
    choose y hy using fun i => (h.image (continuous_apply i)).bddAbove
    exact ⟨h.isClosed, x, y, fun z hz => ⟨fun i => hx i ⟨z, hz, rfl⟩, fun i => hy i ⟨z, hz, rfl⟩⟩⟩
  · rintro ⟨h, x, y, hC⟩
    exact isCompact_Icc.of_isClosed_subset h hC

end Tychonoff

section Bilinear

theorem _root_.TopologyViaLogic.TensorIdeal.bot_left {A : Type u} {B : Type v} [Frame A]
    [Frame B] (I : TensorIdeal A B) (b : B) : (⊥, b) ∈ I.carrier := by
  simpa using I.sSup_left ∅ b (by simp)

theorem _root_.TopologyViaLogic.TensorIdeal.bot_right {A : Type u} {B : Type v} [Frame A]
    [Frame B] (I : TensorIdeal A B) (a : A) : (a, ⊥) ∈ I.carrier := by
  simpa using I.sSup_right a ∅ (by simp)

theorem _root_.TopologyViaLogic.TensorIdeal.sup_left {A : Type u} {B : Type v} [Frame A]
    [Frame B] (I : TensorIdeal A B) {a a' : A} {b : B} (h : (a, b) ∈ I.carrier)
    (h' : (a', b) ∈ I.carrier) : (a ⊔ a', b) ∈ I.carrier := by
  rw [← sSup_pair]
  exact I.sSup_left _ _ (by rintro _ (rfl | rfl); exacts [h, h'])

theorem _root_.TopologyViaLogic.TensorIdeal.sup_right {A : Type u} {B : Type v} [Frame A]
    [Frame B] (I : TensorIdeal A B) {a : A} {b b' : B} (h : (a, b) ∈ I.carrier)
    (h' : (a, b') ∈ I.carrier) : (a, b ⊔ b') ∈ I.carrier := by
  rw [← sSup_pair]
  exact I.sSup_right _ _ (by rintro _ (rfl | rfl); exacts [h, h'])

theorem prod_sat_toTensor {I : TensorIdeal D.Ω E.Ω} {x : D.pt} {y : E.pt} :
    (prod D E).sat (x, y) I.toTensor ↔ ∃ p ∈ I.carrier, D.sat x p.1 ∧ E.sat y p.2 := by
  have e : I.toTensor = ⨆ p : I.carrier, tmul p.1.1 p.1.2 :=
    (iSup_subtype (p := (· ∈ I.carrier)) (f := fun p => tmul p.1.1 p.1.2)).symm
  refine (Iff.of_eq (congrArg ((prod D E).sat (x, y)) e)).trans ((prod_sat_iSup x y _ _).trans ?_)
  exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩

/-- Lemma 8.5.3. The bilinear ideals of the book are our `TensorIdeal`s. -/
theorem toTensor_mem_conj_prod_iff {C : Set D.pt} {K : Set E.pt} (hC : D.IsCompactSet C)
    (hK : E.IsCompactSet K) (I : TensorIdeal D.Ω E.Ω) :
    (I.toTensor : (prod D E).Ω) ∈ (prod D E).conj (C ×ˢ K) ↔
      ∃ p ∈ I.carrier, p.1 ∈ D.conj C ∧ p.2 ∈ E.conj K := by
  constructor
  · intro H
    have step : ∀ y ∈ K, ∃ a ∈ D.conj C, ∃ b, (a, b) ∈ I.carrier ∧ E.sat y b := by
      intro y hy
      obtain ⟨a, ⟨b, hab, hb⟩, ha⟩ := hC.exists_mem_of_directed
        {a | ∃ b, (a, b) ∈ I.carrier ∧ E.sat y b} ⟨⊥, ⊤, I.bot_left ⊤, sat_top⟩ (by
          rintro a ⟨b, hab, hb⟩ a' ⟨b', hab', hb'⟩
          exact ⟨a ⊔ a', ⟨b ⊓ b', I.sup_left (I.lower le_rfl inf_le_left hab)
            (I.lower le_rfl inf_le_right hab'), sat_inf.2 ⟨hb, hb'⟩⟩, le_sup_left, le_sup_right⟩)
        (fun x hx => by
          obtain ⟨p, hp, hpx, hpy⟩ := prod_sat_toTensor.1 (H (x, y) ⟨hx, hy⟩)
          exact (sat_sSup _).2 ⟨p.1, ⟨p.2, hp, hpy⟩, hpx⟩)
      exact ⟨a, ha, b, hab, hb⟩
    obtain ⟨b, ⟨a, ha, hab⟩, hb⟩ := hK.exists_mem_of_directed
      {b | ∃ a ∈ D.conj C, (a, b) ∈ I.carrier} ⟨⊥, ⊤, fun _ _ => sat_top, I.bot_right ⊤⟩ (by
        rintro b ⟨a, ha, hab⟩ b' ⟨a', ha', hab'⟩
        exact ⟨b ⊔ b', ⟨a ⊓ a', fun x hx => sat_inf.2 ⟨ha x hx, ha' x hx⟩,
          I.sup_right (I.lower inf_le_left le_rfl hab) (I.lower inf_le_right le_rfl hab')⟩,
          le_sup_left, le_sup_right⟩)
      (fun y hy => by
        obtain ⟨a, ha, b, hab, hb⟩ := step y hy
        exact (sat_sSup _).2 ⟨b, ⟨a, ha, hab⟩, hb⟩)
    exact ⟨(a, b), hab, ha, hb⟩
  · rintro ⟨p, hp, h1, h2⟩ ⟨x, y⟩ ⟨hx, hy⟩
    exact prod_sat_toTensor.2 ⟨p, hp, h1 x hx, h2 y hy⟩

end Bilinear

section LocallyCompact

theorem sat_finsetSup {ι : Type*} (T : Finset ι) (b : ι → D.Ω) {x : D.pt} :
    D.sat x (T.sup b) ↔ ∃ i ∈ T, D.sat x (b i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T _ ih =>
    rw [Finset.sup_insert, ← sSup_pair, sat_sSup, Finset.exists_mem_insert, ← ih]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]

/-- Definition 8.5.4. Local compactness, for an arbitrary system. -/
def IsLocallyCompact (D : TopSystem.{u, v}) : Prop :=
  ∀ x a, D.sat x a → ∃ (C : Set D.pt) (b : D.Ω),
    D.IsCompactSet C ∧ D.sat x b ∧ D.extent b ⊆ C ∧ C ⊆ D.extent a

/-- For spaces this is Mathlib's `LocallyCompactSpace`. -/
theorem isLocallyCompact_ofSpace_iff {X : Type u} [TopologicalSpace X] :
    (ofSpace X).IsLocallyCompact ↔ LocallyCompactSpace X := by
  constructor
  · refine fun h => ⟨fun x n hn => ?_⟩
    obtain ⟨U, hUn, hU, hx⟩ := mem_nhds_iff.1 hn
    obtain ⟨C, b, hC, hxb, hbC, hCU⟩ := h x (⟨U, hU⟩ : Opens X) hx
    exact ⟨C, mem_nhds_iff.2 ⟨_, hbC, Opens.isOpen b, hxb⟩, subset_trans hCU hUn,
      isCompactSet_ofSpace_iff.1 hC⟩
  · intro h x a hx
    obtain ⟨C, hCn, hCa, hC⟩ := h.local_compact_nhds x _ ((Opens.isOpen a).mem_nhds hx)
    obtain ⟨U, hUC, hU, hxU⟩ := mem_nhds_iff.1 hCn
    exact ⟨C, (⟨U, hU⟩ : Opens X), isCompactSet_ofSpace_iff.2 hC, hxU, hUC, hCa⟩

/-- Example 8.5.5 (i). -/
theorem isLocallyCompact_real : (ofSpace ℝ).IsLocallyCompact :=
  isLocallyCompact_ofSpace_iff.2 inferInstance

/-- Example 8.5.5 (ii). -/
theorem isLocallyCompact_kahn (X : Type u) : (kahn X).IsLocallyCompact := by
  rintro s a ⟨l, hl, hs⟩
  exact ⟨_, KahnFrame.starts l, isCompactSet_extent_starts l, kahn_sat_starts.2 hs, subset_rfl,
    fun t ht => ⟨l, hl, kahn_sat_starts.1 ht⟩⟩

/-- Lemma 8.5.6. A compact set covered by finitely many opens `b ∈ T` can be split along them. -/
theorem IsLocallyCompact.exists_split (hD : D.IsLocallyCompact) {K : Set D.pt}
    (hK : D.IsCompactSet K) {ι : Type*} (T : Finset ι) (b : ι → D.Ω)
    (hKT : T.sup b ∈ D.conj K) :
    ∃ (U : ι → D.Ω) (L : ι → Set D.pt),
      (∀ i ∈ T, D.IsCompactSet (L i) ∧ D.extent (U i) ⊆ L i ∧ L i ⊆ D.extent (b i)) ∧
        T.sup U ∈ D.conj K := by
  let P (i : ι) (u : D.Ω) : Prop :=
    ∃ L, D.IsCompactSet L ∧ D.extent u ⊆ L ∧ L ⊆ D.extent (b i)
  have bot (i) : P i ⊥ := ⟨∅, isCompactSet_of_finite Set.finite_empty,
    fun _ hx => (not_sat_bot hx).elim, Set.empty_subset _⟩
  have sup {i u u'} : P i u → P i u' → P i (u ⊔ u') := by
    rintro ⟨L, h1, h2, h3⟩ ⟨L', h1', h2', h3'⟩
    refine ⟨L ∪ L', ?_, fun x hx => ?_, Set.union_subset h3 h3'⟩
    · rw [isCompactSet_iff_isCompact] at h1 h1' ⊢
      exact h1.union h1'
    · rw [mem_extent, ← sSup_pair, sat_sSup] at hx
      obtain ⟨w, rfl | rfl, hx⟩ := hx
      exacts [.inl (h2 hx), .inr (h2' hx)]
  obtain ⟨_, ⟨U, hU, rfl⟩, hKU⟩ := hK.exists_mem_of_directed
    {u | ∃ U : ι → D.Ω, (∀ i ∈ T, P i (U i)) ∧ T.sup U = u} ⟨_, fun _ => ⊥, fun i _ => bot i, rfl⟩
    (by
      rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩
      exact ⟨_, ⟨U ⊔ U', fun i hi => sup (hU i hi) (hU' i hi), rfl⟩,
        Finset.sup_mono_fun fun _ _ => le_sup_left, Finset.sup_mono_fun fun _ _ => le_sup_right⟩)
    (fun x hx => by
      obtain ⟨i, hi, hxi⟩ := (sat_finsetSup T b).1 (hKT x hx)
      obtain ⟨L, u, hL, hxu, huL, hLb⟩ := hD x _ hxi
      classical
      refine (sat_sSup _).2 ⟨_, ⟨fun j => if j = i then u else ⊥, fun j _ => ?_, rfl⟩, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using ⟨L, hL, huL, hLb⟩
        · simpa [h] using bot j
      · refine sat_mono ?_ hxu
        simpa using Finset.le_sup (f := fun j => if j = i then u else ⊥) hi)
  choose! L hL using hU
  exact ⟨U, L, hL, hKU⟩

/-- The remark after Lemma 8.5.6: interpolation between a compact set and an open. -/
theorem IsLocallyCompact.interpolate (hD : D.IsLocallyCompact) {K : Set D.pt}
    (hK : D.IsCompactSet K) {b : D.Ω} (h : b ∈ D.conj K) :
    ∃ u ∈ D.conj K, ∃ L, D.IsCompactSet L ∧ D.extent u ⊆ L ∧ L ⊆ D.extent b := by
  obtain ⟨U, L, hL, hKU⟩ := hD.exists_split hK {()} (fun _ => b) (by simpa using h)
  exact ⟨U (), by simpa using hKU, L (), hL () (by simp)⟩

/-- Interpolation in terms of filters: a member of a Scott open filter `F` belongs to some Scott
open filter bounded below by a member of `F`. -/
theorem IsLocallyCompact.exists_scottFilter (hD : D.IsLocallyCompact) (hL : D.IsLocalic)
    (hS : D.IsSpatial) (F : ScottFilters D.Ω) {b : D.Ω} (hb : b ∈ F.1) :
    ∃ K : ScottFilters D.Ω, b ∈ K.1 ∧ ∃ u ∈ F.1, ∀ c ∈ K.1, u ≤ c := by
  have e := hL.conj_pointsOf F.2
  obtain ⟨u, hu, L, hLc, huL, hLb⟩ :=
    hD.interpolate (hL.isCompactSet_pointsOf F.2) (b := b) (by rw [e]; exact hb)
  rw [e] at hu
  exact ⟨⟨D.conj L, hLc⟩, hLb, u, hu, fun c hc => hS.le_of_forall_sat fun x hx => hc x (huL hx)⟩

/-- The Scott open filter of the opens satisfied by a point. -/
def pointFilter (x : D.pt) : ScottFilters D.Ω :=
  ⟨D.conj {x}, isCompactSet_of_finite (Set.finite_singleton x)⟩

@[simp] theorem mem_pointFilter {x : D.pt} {a : D.Ω} : a ∈ (pointFilter x).1 ↔ D.sat x a := by
  simp [pointFilter]

/-- The generalized extent `E(a) = {F ∈ QD | F ⊨ a}` is a Scott open filter of `QD`. -/
theorem isScottOpenFilterOf_extent (a : D.Ω) :
    IsScottOpenFilterOf {F : ScottFilters D.Ω | a ∈ F.1} where
  upper _ _ h ha := h ha
  inacc _ hne hd _ hF ha := ((ScottFilters.isLUB_iff hne hd).1 hF a).1 ha
  top_mem := trivial
  inf_mem h h' := ⟨h, h'⟩

/-- The surjectivity part of Theorem 8.5.7. -/
theorem IsLocallyCompact.exists_forall_mem_iff (hD : D.IsLocallyCompact) (hL : D.IsLocalic)
    (hS : D.IsSpatial) {G : Set (ScottFilters D.Ω)} (hG : IsScottOpenFilterOf G) :
    ∃ a : D.Ω, ∀ F : ScottFilters D.Ω, a ∈ F.1 ↔ F ∈ G := by
  let W : Set D.Ω := {b | ∃ F ∈ G, ∀ c ∈ F.1, b ≤ c}
  refine ⟨sSup W, fun F => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨b, ⟨F', hF', hb⟩, hbF⟩ := F.2.exists_mem_of_directed W
      ⟨⊥, ⊤, hG.top_mem, fun _ _ => bot_le⟩ (by
        rintro b ⟨F₁, hF, hb⟩ b' ⟨F₂, hF', hb'⟩
        exact ⟨b ⊔ b', ⟨F₁ ⊓ F₂, hG.inf_mem hF hF', fun c hc => sup_le (hb c hc.1) (hb' c hc.2)⟩,
          le_sup_left, le_sup_right⟩) h
    exact hG.upper (show F' ≤ F from fun c hc => F.2.upper (hb c hc) hbF) hF'
  · let T : Set (ScottFilters D.Ω) := {K | ∃ u ∈ F.1, ∀ c ∈ K.1, u ≤ c}
    have hne : T.Nonempty := by
      obtain ⟨K, -, hK⟩ := hD.exists_scottFilter hL hS F F.2.top_mem
      exact ⟨K, hK⟩
    have hd : DirectedOn (· ≤ ·) T := by
      rintro K ⟨u, hu, hK⟩ K' ⟨u', hu', hK'⟩
      obtain ⟨M, hM, hM'⟩ := hD.exists_scottFilter hL hS F (F.2.inf_mem hu hu')
      exact ⟨M, hM', fun c hc => M.2.upper (inf_le_left.trans (hK c hc)) hM,
        fun c hc => M.2.upper (inf_le_right.trans (hK' c hc)) hM⟩
    have hF : IsLUB T F := (ScottFilters.isLUB_iff hne hd).2 fun c =>
      ⟨fun hc => (hD.exists_scottFilter hL hS F hc).imp fun K hK => ⟨hK.2, hK.1⟩,
        fun ⟨K, ⟨u, hu, hK⟩, hc⟩ => F.2.upper (hK c hc) hu⟩
    obtain ⟨K, ⟨u, hu, hK⟩, hKG⟩ := hG.inacc T hne hd F hF h
    exact F.2.upper (le_sSup ⟨K, hKG, hK⟩) hu

/-- Theorem 8.5.7. For a locally compact spatial locale, the opens are the Scott open filters
of `QD`. -/
noncomputable def IsLocallyCompact.extentIso (hD : D.IsLocallyCompact) (hL : D.IsLocalic)
    (hS : D.IsSpatial) : D.Ω ≃o {G : Set (ScottFilters D.Ω) // IsScottOpenFilterOf G} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun a => ⟨{F : ScottFilters D.Ω | a ∈ F.1}, isScottOpenFilterOf_extent a⟩)
      fun a b => ⟨fun h => hS.le_of_forall_sat fun x hx => by
          have h' : ∀ F : ScottFilters D.Ω, a ∈ F.1 → b ∈ F.1 := fun F hF => h hF
          exact mem_pointFilter.1 (h' (pointFilter x) (mem_pointFilter.2 hx)),
        fun h F hF => F.2.upper h hF⟩)
    fun G => (hD.exists_forall_mem_iff hL hS G.2).imp fun _ h =>
      Subtype.ext (Set.ext fun F => h F)

/-- Theorem 8.5.8, for systems: the product of two spatial systems is spatial if the first one is
locally compact. -/
theorem IsSpatial.prod (hD : D.IsSpatial) (hE : E.IsSpatial) (hc : D.IsLocallyCompact) :
    (TopSystem.prod D E).IsSpatial := by
  refine ((isSpatial_tfae _).out 1 3 :).2 fun (c : Tensor D.Ω E.Ω) (d : Tensor D.Ω E.Ω) h => ?_
  rw [← iSup_tmul_le c]
  refine iSup_le fun ⟨⟨a, b⟩, hab⟩ => ?_
  let I := TensorIdeal.below d
  have hI : I.toTensor = d := toTensor_below d
  have rect {x y} (hx : D.sat x a) (hy : E.sat y b) :
      (TopSystem.prod D E).sat (x, y) I.toTensor := by
    rw [hI]
    exact h _ (sat_mono (D := TopSystem.prod D E) hab ((prod_sat_tmul x y a b).2 ⟨hx, hy⟩))
  suffices H : (a, b) ∈ I.carrier from H
  refine I.lower ?_ le_rfl (I.sSup_left {a' | (a', b) ∈ I.carrier} b fun _ h => h)
  refine hD.le_of_forall_sat fun x hx => ?_
  obtain ⟨K, u, hK, hxu, huK, hKa⟩ := hc x a hx
  refine (sat_sSup _).2 ⟨u, ?_, hxu⟩
  refine I.lower le_rfl ?_ (I.sSup_right u {b' | (u, b') ∈ I.carrier} fun _ h => h)
  refine hE.le_of_forall_sat fun y hy => ?_
  obtain ⟨p, hp, hpK, hpy⟩ := (toTensor_mem_conj_prod_iff hK
    (isCompactSet_of_finite (Set.finite_singleton y)) I).1 (by
      rintro ⟨x', y'⟩ ⟨hx', rfl⟩
      exact rect (hKa hx') hy)
  exact (sat_sSup _).2 ⟨p.2, I.lower (hD.le_of_forall_sat fun z hz => hpK z (huK hz)) le_rfl hp,
    hpy y rfl⟩

/-- Theorem 8.5.8. If `X` is locally compact, the product of `X` and `Y` as topological systems is
already spatial. -/
theorem isSpatial_prod_ofSpace (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace X] :
    (TopSystem.prod (ofSpace X) (ofSpace Y)).IsSpatial :=
  (isSpatial_ofSpace X).prod (isSpatial_ofSpace Y) (isLocallyCompact_ofSpace_iff.2 inferInstance)

end LocallyCompact

end TopSystem

end TopologyViaLogic
