module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Basic
public import TopologyViaLogic.Chapter8.CompactProduct

/-!
# Section 8.6: local compactness and function spaces

For spatial locales `D` and `E` with `D` locally compact, the locale `F` of Theorem 8.6.2 is
`funLocale D E`. Its points are identified with the continuous maps from `D` to `E` by
`funPointEquiv`; `funSystem D E` is the same locale with the maps themselves as points, and its
spatialization is the function space with the compact-open topology.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ w

namespace TopologyViaLogic

theorem finsetInf_prop_iff {ι : Type*} (T : Finset ι) (p : ι → Prop) :
    T.inf p ↔ ∀ i ∈ T, p i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T _ ih => rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]; exact Iff.rfl

/-- An inequality between homomorphisms out of `Fr⟨G | R⟩` can be checked on generators. -/
theorem Fr.le_of_forall_of_le {G : Type u} {R : FreeFrame G → FreeFrame G → Prop} {B : Type v}
    [Frame B] {h k : FrameHom (Fr R) B} (H : ∀ g, h (Fr.of R g) ≤ k (Fr.of R g)) (x : Fr R) :
    h x ≤ k x := by
  obtain ⟨a, rfl⟩ := Fr.mk_surjective x
  rw [FreeFrame.eq_iSup a]
  simp only [map_iSup, map_finset_inf]
  exact iSup_mono fun s => Finset.inf_mono_fun fun g _ => H g

/-- A point of `Fr⟨G | R⟩` on a general element, in terms of its values on generators. -/
theorem Fr.point_mk_iff {G : Type u} {R : FreeFrame G → FreeFrame G → Prop}
    (z : FrameHom (Fr R) Prop) (a : FreeFrame G) :
    z (Fr.mk R a) ↔ ∃ s : {s : Finset G // OrderDual.toDual s ∈ a.toLowerSet},
      ∀ g ∈ s.1, z (Fr.of R g) := by
  conv_lhs => rw [FreeFrame.eq_iSup a, map_iSup, map_iSup, iSup_Prop_eq]
  refine exists_congr fun s => ?_
  rw [map_finset_inf, map_finset_inf, finsetInf_prop_iff]
  exact Iff.rfl

namespace TopSystem

section Pointwise

/-- The pointwise topology on the continuous functions from `ℝ` to `ℝ`. -/
abbrev pointwiseTopology : TopologicalSpace C(ℝ, ℝ) :=
  TopologicalSpace.induced (fun f x => f x) Pi.topologicalSpace

/-- Example 8.6.1. Evaluation is not continuous for the pointwise topology. -/
theorem not_continuous_eval_pointwise :
    ¬ @Continuous (ℝ × C(ℝ, ℝ)) ℝ (@instTopologicalSpaceProd _ _ _ pointwiseTopology) _
      fun p => p.2 p.1 := by
  let _ : TopologicalSpace C(ℝ, ℝ) := pointwiseTopology
  intro h
  have h0 : (fun p : ℝ × C(ℝ, ℝ) => p.2 p.1) ⁻¹' Set.Ioo (-1) 1 ∈
      nhds ((0 : ℝ), ContinuousMap.const ℝ (0 : ℝ)) :=
    h.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h0
  rw [nhds_induced, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, hI, t, ht, htW⟩ := hW
  obtain ⟨x, hxU, hxI⟩ := ((infinite_of_mem_nhds 0 hU).sdiff hI).nonempty
  let f : C(ℝ, ℝ) := ⟨fun z => 2 * ∏ i ∈ hI.toFinset, (z - i) / (x - i), by fun_prop⟩
  have hf : f ∈ V := hWV <| htW fun i hi => by
    have : f i = 0 := by
      change 2 * ∏ j ∈ hI.toFinset, (i - j) / (x - j) = 0
      rw [Finset.prod_eq_zero (hI.mem_toFinset.2 hi) (by simp), mul_zero]
    change f i ∈ t i
    rw [this]
    exact mem_of_mem_nhds (ht i)
  have hfx : f x = 2 := by
    change 2 * ∏ j ∈ hI.toFinset, (x - j) / (x - j) = 2
    rw [Finset.prod_eq_one, mul_one]
    intro j hj
    exact div_self (sub_ne_zero.2 fun e => hxI (e ▸ hI.mem_toFinset.1 hj))
  have := (hUV (Set.mk_mem_prod hxU hf)).2
  change f x < 1 at this
  rw [hfx] at this
  norm_num at this

end Pointwise

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

section Spatial

theorem IsSpatial.ext (hD : D.IsSpatial) {a b : D.Ω} (h : ∀ x, D.sat x a ↔ D.sat x b) : a = b :=
  le_antisymm (hD.le_of_forall_sat fun x => (h x).1) (hD.le_of_forall_sat fun x => (h x).2)

/-- For maps out of a spatial system, a function on opens that is compatible with satisfaction
is automatically a frame homomorphism. -/
def homOfSpatial (hD : D.IsSpatial) (f : D.pt → E.pt) (φ : E.Ω → D.Ω)
    (h : ∀ x b, D.sat x (φ b) ↔ E.sat (f x) b) : Hom D E where
  pt := f
  Ω :=
    { toFun := φ
      map_top' := hD.ext fun x => (h x ⊤).trans (iff_of_true sat_top sat_top)
      map_inf' := fun b c => hD.ext fun x => by rw [h, sat_inf, sat_inf, h, h]
      map_sSup' := fun S => hD.ext fun x => by
        rw [h, sat_sSup, sat_sSup, Set.exists_mem_image]
        simp only [h] }
  sat_iff := h

end Spatial

section Order

/-- The order on continuous maps, `f ⊑ g` iff `Ωf(b) ≤ Ωg(b)` for all `b`. -/
instance : Preorder (Hom D E) where
  le f g := ∀ b, f.Ω b ≤ g.Ω b
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' b := (h b).trans (h' b)

theorem hom_le_iff {f g : Hom D E} : f ≤ g ↔ ∀ b, f.Ω b ≤ g.Ω b := Iff.rfl

/-- Theorem 8.6.2 (ii), second equivalence: for spatial `D` the order is pointwise. -/
theorem hom_le_iff_spec (hD : D.IsSpatial) {f g : Hom D E} :
    f ≤ g ↔ ∀ x, E.Spec (f.pt x) (g.pt x) := by
  constructor
  · exact fun h x b hb => (g.sat_iff x b).1 (sat_mono (h b) ((f.sat_iff x b).2 hb))
  · exact fun h b => hD.le_of_forall_sat fun x hx =>
      (g.sat_iff x b).2 (h x b ((f.sat_iff x b).1 hx))

/-- Theorem 8.6.2 (iii), the construction of directed joins of continuous maps. -/
theorem exists_directed_join (hD : D.IsSpatial) (hE : E.IsLocalic) {Z : Set (Hom D E)}
    (hne : Z.Nonempty) (hd : DirectedOn (· ≤ ·) Z) :
    ∃ h : Hom D E, (∀ x, E.IsDisjunction ((fun f : Hom D E => f.pt x) '' Z) (h.pt x)) ∧
      ∀ b, h.Ω b = ⨆ f ∈ Z, f.Ω b := by
  have H (x : D.pt) : ∃ y, E.IsDisjunction ((fun f : Hom D E => f.pt x) '' Z) y := by
    refine hE.exists_isDisjunction (hne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    obtain ⟨k, hk, hfk, hgk⟩ := hd f hf g hg
    exact ⟨_, ⟨k, hk, rfl⟩, (hom_le_iff_spec hD).1 hfk x, (hom_le_iff_spec hD).1 hgk x⟩
  choose p hp using H
  refine ⟨homOfSpatial hD p (fun b => ⨆ f ∈ Z, f.Ω b) fun x b => ?_, hp, fun _ => rfl⟩
  rw [hp x b, Set.exists_mem_image, ← sSup_image, sat_sSup, Set.exists_mem_image]
  simp only [Hom.sat_iff]

/-- The join of Theorem 8.6.2 (iii) is a least upper bound. -/
theorem isLUB_of_Ω_eq {Z : Set (Hom D E)} {h : Hom D E} (H : ∀ b, h.Ω b = ⨆ f ∈ Z, f.Ω b) :
    IsLUB Z h :=
  ⟨fun f hf b => (le_iSup₂_of_le f hf le_rfl).trans (H b).ge,
    fun _ hg b => (H b).trans_le (iSup₂_le fun _ hf => hg hf b)⟩

end Order

section FunLocale

variable (D E) in
/-- The relations of Theorem 8.6.2. The generator `(K, b)` is the book's `[K → b]`. Finite
meets are split into empty and binary ones. -/
inductive FunRel : FreeFrame (ScottFilters D.Ω × E.Ω) → FreeFrame (ScottFilters D.Ω × E.Ω) → Prop
  | top (K) : FunRel ⊤ (.of (K, ⊤))
  | inf (K b c) : FunRel (.of (K, b) ⊓ .of (K, c)) (.of (K, b ⊓ c))
  | directed (K) (T : Set E.Ω) (hne : T.Nonempty) (hd : DirectedOn (· ≤ ·) T) :
      FunRel (⨆ b ∈ T, .of (K, b)) (.of (K, sSup T))
  | top_left (b) : FunRel ⊤ (.of (⊤, b))
  | inf_left (K L b) : FunRel (.of (K, b) ⊓ .of (L, b)) (.of (K ⊓ L, b))
  | directed_left (S : Set (ScottFilters D.Ω)) (hne : S.Nonempty) (hd : DirectedOn (· ≤ ·) S)
      (K) (hK : IsLUB S K) (b) : FunRel (⨆ L ∈ S, .of (L, b)) (.of (K, b))
  | sup (K) (T : Finset E.Ω) :
      FunRel (⨆ L : {L : E.Ω → ScottFilters D.Ω // T.inf L ≤ K}, T.inf fun b => .of (L.1 b, b))
        (.of (K, T.sup id))

variable (D E) in
/-- The frame `ΩF` of Theorem 8.6.2. -/
def FunFrame : Type (max v v₁) := Fr (SymmRel (FunRel D E))

instance : Frame (FunFrame D E) := inferInstanceAs (Frame (Fr _))

/-- The generator `[K → b]`. -/
def into (K : ScottFilters D.Ω) (b : E.Ω) : FunFrame D E := Fr.of (SymmRel (FunRel D E)) (K, b)

/-- The conditions for a predicate on generators to be a point of `F`. -/
structure IsFunPoint (φ : ScottFilters D.Ω → E.Ω → Prop) : Prop where
  top : ∀ K, φ K ⊤
  inf : ∀ K b c, φ K (b ⊓ c) ↔ φ K b ∧ φ K c
  directed : ∀ K (T : Set E.Ω), T.Nonempty → DirectedOn (· ≤ ·) T →
    (φ K (sSup T) ↔ ∃ b ∈ T, φ K b)
  top_left : ∀ b, φ ⊤ b
  inf_left : ∀ K L b, φ (K ⊓ L) b ↔ φ K b ∧ φ L b
  directed_left : ∀ S : Set (ScottFilters D.Ω), S.Nonempty → DirectedOn (· ≤ ·) S →
    ∀ K, IsLUB S K → ∀ b, (φ K b ↔ ∃ L ∈ S, φ L b)
  sup : ∀ K (T : Finset E.Ω), φ K (T.sup id) ↔
    ∃ L : E.Ω → ScottFilters D.Ω, T.inf L ≤ K ∧ ∀ b ∈ T, φ (L b) b

theorem validates_funRel_iff {φ : ScottFilters D.Ω × E.Ω → Prop} :
    Validates (SymmRel (FunRel D E)) φ ↔ IsFunPoint fun K b => φ (K, b) := by
  have hsup (K : ScottFilters D.Ω) (T : Finset E.Ω) :
      FreeFrame.lift φ (⨆ L : {L : E.Ω → ScottFilters D.Ω // T.inf L ≤ K},
        T.inf fun b => .of (L.1 b, b)) ↔
      ∃ L : E.Ω → ScottFilters D.Ω, T.inf L ≤ K ∧ ∀ b ∈ T, φ (L b, b) := by
    rw [map_iSup, iSup_Prop_eq]
    simp only [map_finset_inf, finsetInf_prop_iff, Function.comp_apply, FreeFrame.lift_of,
      Subtype.exists, exists_prop]
  rw [validates_symmRel_iff]
  constructor
  · intro h
    refine ⟨fun K => ?_, fun K b c => ?_, fun K T hne hd => ?_, fun b => ?_, fun K L b => ?_,
      fun S hne hd K hK b => ?_, fun K T => ?_⟩
    · simpa using h _ _ (.top K)
    · simpa using (h _ _ (.inf K b c)).symm
    · simpa [map_iSup] using (h _ _ (.directed K T hne hd)).symm
    · simpa using h _ _ (.top_left b)
    · simpa using (h _ _ (.inf_left K L b)).symm
    · simpa [map_iSup] using (h _ _ (.directed_left S hne hd K hK b)).symm
    · have := h _ _ (.sup K T)
      rw [FreeFrame.lift_of] at this
      exact (Iff.of_eq this.symm).trans (hsup K T)
  · rintro h _ _ (K | ⟨K, b, c⟩ | ⟨K, T, hne, hd⟩ | b | ⟨K, L, b⟩ | ⟨S, hne, hd, K, hK, b⟩ | ⟨K, T⟩)
    · simpa using h.top K
    · simpa using (h.inf K b c).symm
    · simpa [map_iSup] using (h.directed K T hne hd).symm
    · simpa using h.top_left b
    · simpa using (h.inf_left K L b).symm
    · simpa [map_iSup] using (h.directed_left S hne hd K hK b).symm
    · rw [FreeFrame.lift_of]
      exact propext ((hsup K T).trans (h.sup K T).symm)

/-- Theorem 8.6.2 (i), first half: every continuous map gives a point of `F`. -/
theorem isFunPoint_of_hom (hDL : D.IsLocalic) (hDS : D.IsSpatial) (hc : D.IsLocallyCompact)
    (f : Hom D E) : IsFunPoint fun (K : ScottFilters D.Ω) b => f.Ω b ∈ K.1 where
  top K := by rw [map_top]; exact K.2.top_mem
  inf K b c := by
    rw [map_inf]
    exact ⟨fun h => ⟨K.2.upper inf_le_left h, K.2.upper inf_le_right h⟩,
      fun h => K.2.inf_mem h.1 h.2⟩
  directed K T hne hd := by
    constructor
    · intro h
      rw [map_sSup] at h
      obtain ⟨_, ⟨b, hb, rfl⟩, hbK⟩ := K.2.exists_mem_of_directed _ (hne.image _)
        (directedOn_image.2 (hd.mono' fun _ _ _ _ h => OrderHomClass.mono f.Ω h)) h
      exact ⟨b, hb, hbK⟩
    · exact fun ⟨b, hb, h⟩ => K.2.upper (OrderHomClass.mono f.Ω (le_sSup hb)) h
  top_left _ := trivial
  inf_left _ _ _ := Iff.rfl
  directed_left S hne hd K hK b := (ScottFilters.isLUB_iff hne hd).1 hK (f.Ω b)
  sup K T := by
    have e : f.Ω (T.sup id) = T.sup f.Ω := map_finset_sup f.Ω T id
    constructor
    · intro h
      have hK := hDL.conj_pointsOf K.2
      obtain ⟨U, L, hL, hU⟩ := hc.exists_split (hDL.isCompactSet_pointsOf K.2) T f.Ω
        (by rw [hK, ← e]; exact h)
      rw [hK] at hU
      classical
      let L' (b : E.Ω) : ScottFilters D.Ω :=
        if hb : b ∈ T then ⟨D.conj (L b), (hL b hb).1⟩ else ⊤
      have hL' (b) (hb : b ∈ T) : L' b = ⟨D.conj (L b), (hL b hb).1⟩ := dite_eq_left hb
      refine ⟨L', fun c hc => ?_, fun b hb => ?_⟩
      · refine K.2.upper (Finset.sup_le fun b hb => ?_) hU
        have := (ScottFilters.mem_finsetInf T _).1 hc b hb
        rw [hL' b hb] at this
        exact hDS.le_of_forall_sat fun x hx => this x ((hL b hb).2.1 hx)
      · rw [hL' b hb]
        exact (hL b hb).2.2
    · rintro ⟨L, hLK, hL⟩
      rw [e]
      exact hLK ((ScottFilters.mem_finsetInf T L).2 fun b hb =>
        (L b).2.upper (Finset.le_sup hb) (hL b hb))

/-- Theorem 8.6.2 (i), second half: every point of `F` comes from a continuous map. -/
theorem IsFunPoint.exists_hom (hDL : D.IsLocalic) (hDS : D.IsSpatial) (hc : D.IsLocallyCompact)
    (hEL : E.IsLocalic) {φ : ScottFilters D.Ω → E.Ω → Prop} (hφ : IsFunPoint φ) :
    ∃ f : Hom D E, ∀ K b, f.Ω b ∈ K.1 ↔ φ K b := by
  have mono_left {K L b} (h : K ≤ L) (hK : φ K b) : φ L b :=
    ((hφ.inf_left K L b).1 (by rwa [inf_eq_left.2 h])).2
  have mono_right {K b c} (h : b ≤ c) (hb : φ K b) : φ K c :=
    ((hφ.inf K b c).1 (by rwa [inf_eq_left.2 h])).2
  have hpt (x : D.pt) : ∃ y : E.pt, ∀ b, E.sat y b ↔ φ (pointFilter x) b := by
    have up : IsUpperSet {b | φ (pointFilter x) b} := fun b c h hb => mono_right h hb
    have hF : IsCompletelyPrimeFilter {b | φ (pointFilter x) b} :=
      { toIsFilter := .of_inf up (hφ.top _) fun b hb c hc => (hφ.inf _ b c).2 ⟨hb, hc⟩
        exists_mem_of_sSup := fun S hS => by
          obtain ⟨T, hTS, hT⟩ := (directed_iff_finite up).1
            (fun T hne hd h => (hφ.directed _ T hne hd).1 h) S hS
          obtain ⟨L, hLx, hL⟩ := (hφ.sup _ T).1 hT
          by_contra! H
          have H' : ∀ b ∈ T, ∃ u ∈ (L b).1, ¬ D.sat x u := by
            intro b hb
            by_contra! hu
            exact H b (hTS hb) (mono_left (fun u h => mem_pointFilter.2 (hu u h)) (hL b hb))
          choose! U hU hxU using H'
          have := mem_pointFilter.1 (hLx ((ScottFilters.mem_finsetInf T L).2 fun b hb =>
            (L b).2.upper (Finset.le_sup hb) (hU b hb) : T.sup U ∈ (T.inf L).1))
          obtain ⟨b, hb, h⟩ := (sat_finsetSup T U).1 this
          exact hxU b hb h }
    obtain ⟨y, hy⟩ := (isLocalic_iff_bijective.1 hEL).2 (pointOfFilter _ hF)
    exact ⟨y, fun b => Iff.of_eq (DFunLike.congr_fun hy b)⟩
  choose p hp using hpt
  have hop (b : E.Ω) : ∃ a : D.Ω, ∀ K : ScottFilters D.Ω, a ∈ K.1 ↔ φ K b :=
    hc.exists_forall_mem_iff hDL hDS (G := {K | φ K b})
      { upper := fun _ _ h hK => mono_left h hK
        inacc := fun S hne hd K hK h => (hφ.directed_left S hne hd K hK b).1 h
        top_mem := hφ.top_left b
        inf_mem := fun h h' => (hφ.inf_left _ _ b).2 ⟨h, h'⟩ }
  choose ω hω using hop
  exact ⟨homOfSpatial hDS p ω fun x b => mem_pointFilter.symm.trans
    ((hω b (pointFilter x)).trans (hp x b).symm), fun K b => hω b K⟩

variable (D E) in
/-- The locale `F` of Theorem 8.6.2. -/
def funLocale : TopSystem.{max v v₁, max v v₁} := ofFrame (FunFrame D E)

variable (hDL : D.IsLocalic) (hDS : D.IsSpatial) (hc : D.IsLocallyCompact)

/-- The point of `F` given by a continuous map. -/
def funPoint (f : Hom D E) : FrameHom (FunFrame D E) Prop :=
  Fr.lift (fun p : ScottFilters D.Ω × E.Ω => f.Ω p.2 ∈ p.1.1)
    (validates_funRel_iff.2 (isFunPoint_of_hom hDL hDS hc f))

/-- Theorem 8.6.2 (i): `f ⊨ [K → b]` iff `K ⊨ Ωf(b)`. -/
@[simp] theorem funPoint_into (f : Hom D E) (K : ScottFilters D.Ω) (b : E.Ω) :
    funPoint hDL hDS hc f (into K b) ↔ f.Ω b ∈ K.1 :=
  Iff.of_eq (Fr.lift_of _ _ _)

/-- Theorem 8.6.2 (i), in terms of compact sets: `f ⊨ [K → b]` iff `pt f` maps `K` into `b`. -/
theorem funPoint_into_conj (f : Hom D E) {C : Set D.pt} (hC : D.IsCompactSet C) (b : E.Ω) :
    funPoint hDL hDS hc f (into ⟨D.conj C, hC⟩ b) ↔ f.pt '' C ⊆ E.extent b := by
  rw [funPoint_into, Set.image_subset_iff]
  exact forall₂_congr fun x _ => f.sat_iff x b

/-- Theorem 8.6.2 (i). The points of `F` are the continuous maps from `D` to `E`. -/
noncomputable def funPointEquiv (hEL : E.IsLocalic) : Hom D E ≃ (funLocale D E).pt :=
  Equiv.ofBijective (funPoint hDL hDS hc) <| by
    constructor
    · intro f g h
      have key (x b) : D.sat x (f.Ω b) ↔ D.sat x (g.Ω b) := by
        rw [← mem_pointFilter, ← mem_pointFilter, ← funPoint_into hDL hDS hc,
          ← funPoint_into hDL hDS hc, h]
      refine Hom.ext (funext fun x => (isLocalic_iff_bijective.1 hEL).1 ?_)
        (FrameHom.ext fun b => hDS.ext fun x => key x b)
      exact FrameHom.ext fun b => propext
        ((f.sat_iff x b).symm.trans ((key x b).trans (g.sat_iff x b)))
    · intro (z : FrameHom (FunFrame D E) Prop)
      obtain ⟨f, hf⟩ := (validates_funRel_iff.1 ((Fr.homEquiv _ Prop z).2)).exists_hom
        hDL hDS hc hEL
      exact ⟨f, Fr.hom_ext fun p => propext ((funPoint_into hDL hDS hc f p.1 p.2).trans
        (hf p.1 p.2))⟩

/-- Theorem 8.6.2 (ii). The specialization order on the points of `F`; see also
`hom_le_iff_spec`. -/
theorem spec_funPoint_iff {f g : Hom D E} :
    (funLocale D E).Spec (funPoint hDL hDS hc f) (funPoint hDL hDS hc g) ↔ f ≤ g := by
  constructor
  · intro h b
    refine hDS.le_of_forall_sat fun x hx => mem_pointFilter.1 ?_
    exact (funPoint_into hDL hDS hc g _ b).1
      (h _ ((funPoint_into hDL hDS hc f _ b).2 (mem_pointFilter.2 hx)))
  · intro h
    refine Fr.le_of_forall_of_le (h := funPoint hDL hDS hc f) (k := funPoint hDL hDS hc g) ?_
    rintro ⟨K, b⟩ hf
    exact (funPoint_into hDL hDS hc g K b).2
      (K.2.upper (h b) ((funPoint_into hDL hDS hc f K b).1 hf))

/-- Theorem 8.6.2 (iii). A directed set of points of `F` has a join, computed pointwise on both
points and opens. -/
theorem exists_isJoin_funPoint (hEL : E.IsLocalic) {Z : Set (Hom D E)} (hne : Z.Nonempty)
    (hd : DirectedOn (· ≤ ·) Z) :
    ∃ h : Hom D E,
      (funLocale D E).IsJoin (funPoint hDL hDS hc '' Z) (funPoint hDL hDS hc h) ∧
      (∀ x, E.IsJoin ((fun f : Hom D E => f.pt x) '' Z) (h.pt x)) ∧
      ∀ b, h.Ω b = ⨆ f ∈ Z, f.Ω b := by
  obtain ⟨h, h1, h2⟩ := exists_directed_join hDS hEL hne hd
  refine ⟨h, isJoin_iff.2 ⟨?_, fun z hz => ?_⟩, fun x => (h1 x).isJoin, h2⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (spec_funPoint_iff hDL hDS hc).2 ((isLUB_of_Ω_eq h2).1 hf)
  · obtain ⟨g, rfl⟩ := (funPointEquiv hDL hDS hc hEL).surjective z
    exact (spec_funPoint_iff hDL hDS hc).2 ((isLUB_of_Ω_eq h2).2 fun f hf =>
      (spec_funPoint_iff hDL hDS hc).1 (hz _ ⟨f, hf, rfl⟩))

/-- The locale `F` with the continuous maps themselves as points. -/
def funSystem (hDL : D.IsLocalic) (hDS : D.IsSpatial) (hc : D.IsLocallyCompact)
    (E : TopSystem.{u₁, v₁}) : TopSystem.{max u v u₁ v₁, max v v₁} where
  pt := Hom D E
  Ω := FunFrame D E
  sat := funPoint hDL hDS hc

/-- `funSystem` is homeomorphic to the locale `F`. -/
theorem isLocalic_funSystem (hEL : E.IsLocalic) : (funSystem hDL hDS hc E).IsLocalic :=
  isLocalic_iff_bijective.2 (funPointEquiv hDL hDS hc hEL).bijective

/-- The compact-open topology is generated by the sets of maps sending a compact set `C` into
an open `b`. -/
theorem funSystem_topology_eq :
    instTopologicalSpacePt (funSystem hDL hDS hc E) = TopologicalSpace.generateFrom
      {W : Set (Hom D E) | ∃ (C : Set D.pt) (b : E.Ω), D.IsCompactSet C ∧
        W = {f | f.pt '' C ⊆ E.extent b}} := by
  apply le_antisymm
  · refine le_generateFrom ?_
    rintro _ ⟨C, b, hC, rfl⟩
    exact ⟨into ⟨D.conj C, hC⟩ b, Set.ext fun f => funPoint_into_conj hDL hDS hc f hC b⟩
  · rintro _ ⟨c, rfl⟩
    let _ : TopologicalSpace (Hom D E) := TopologicalSpace.generateFrom
      {W : Set (Hom D E) | ∃ (C : Set D.pt) (b : E.Ω), D.IsCompactSet C ∧
        W = {f | f.pt '' C ⊆ E.extent b}}
    obtain ⟨a, rfl⟩ := Fr.mk_surjective c
    change IsOpen {f : Hom D E | funPoint hDL hDS hc f (Fr.mk _ a)}
    have : {f : Hom D E | funPoint hDL hDS hc f (Fr.mk _ a)} =
        ⋃ s : {s : Finset (ScottFilters D.Ω × E.Ω) // OrderDual.toDual s ∈ a.toLowerSet},
          ⋂ p ∈ s.1, {f : Hom D E | f.Ω p.2 ∈ p.1.1} := by
      ext f
      simp only [Set.mem_iUnion, Set.mem_iInter]
      exact (Fr.point_mk_iff (funPoint hDL hDS hc f) a).trans (exists_congr fun s =>
        forall₂_congr fun p _ => funPoint_into hDL hDS hc f p.1 p.2)
    refine this ▸ isOpen_iUnion fun s => isOpen_biInter_finset fun p _ => ?_
    refine TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨D.pointsOf p.1.1, p.2, hDL.isCompactSet_pointsOf p.1.2, Set.ext fun f => ?_⟩
    have := funPoint_into_conj hDL hDS hc f (hDL.isCompactSet_pointsOf p.1.2) p.2
    rw [funPoint_into] at this
    simp only [hDL.conj_pointsOf p.1.2] at this
    exact this

/-- Proposition 8.6.3. Evaluation is continuous for the compact-open topology. By Theorem 8.5.8
the product below is already the spatial one. -/
theorem exists_eval :
    ∃ ev : Hom (prod D (funSystem hDL hDS hc E).spat) E, ∀ x f, ev.pt (x, f) = f.pt x := by
  let F := funSystem hDL hDS hc E
  have hP : (prod D F.spat).IsSpatial := hDS.prod F.isSpatial_spat hc
  refine ⟨homOfSpatial hP (fun p => p.2.pt p.1) (fun b =>
    (⨆ q : {q : D.Ω × ScottFilters D.Ω // ∀ c ∈ q.2.1, q.1 ≤ c},
      tmul q.1.1 (F.spatMap.Ω (into q.1.2 b)) : Tensor D.Ω F.spat.Ω)) ?_, fun _ _ => rfl⟩
  rintro ⟨x, f⟩ b
  refine (prod_sat_iSup x f _ _).trans (Iff.trans ?_ (f.sat_iff x b))
  have key (K : ScottFilters D.Ω) : F.spat.sat f (F.spatMap.Ω (into K b)) ↔ f.Ω b ∈ K.1 :=
    funPoint_into hDL hDS hc f K b
  refine Iff.trans (exists_congr fun q => and_congr_right fun _ => key q.1.2) ?_
  constructor
  · rintro ⟨q, hx, hf⟩
    exact sat_mono (q.2 _ hf) hx
  · intro hx
    obtain ⟨C, u, hC, hxu, huC, hCb⟩ := hc x _ hx
    exact ⟨⟨(u, ⟨D.conj C, hC⟩), fun c hc => hDS.le_of_forall_sat fun y hy => hc y (huC hy)⟩,
      hxu, hCb⟩

end FunLocale

end TopSystem

end TopologyViaLogic
