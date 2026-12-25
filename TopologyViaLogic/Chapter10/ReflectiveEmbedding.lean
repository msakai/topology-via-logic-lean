module

public import TopologyViaLogic.Chapter9.Spectral
public import TopologyViaLogic.Chapter10.FunctionSpaces

/-!
# Chapter 10, Exercises 7 and 8: embedding-projection pairs

`IsEP i p` says that `(i, p)` is an embedding-projection pair, so that `i` is a reflective embedding
with reflector `p`. We also collect here the facts about joins of families of continuous maps that
the bilimit construction needs, `IsHomJoin f h` meaning that `h` is the join of the maps `f i`, and
the action of products, sums and function spaces on maps.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ w

namespace TopologyViaLogic.TopSystem

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}} {F : TopSystem.{u₂, v₂}}
  {G : TopSystem.{u₃, v₃}}

section Homs

/-- A continuous map into a localic system is determined by its action on the opens. -/
theorem IsLocalic.hom_ext (hE : E.IsLocalic) {f g : Hom D E} (h : ∀ b, f.Ω b = g.Ω b) : f = g :=
  Hom.ext (funext fun x => (isLocalic_iff_bijective.1 hE).1 (DFunLike.ext _ _ fun b => propext <|
    (f.sat_iff x b).symm.trans ((by rw [h b]) : _ ↔ _) |>.trans (g.sat_iff x b)))
    (FrameHom.ext h)

/-- The order on the continuous maps into a localic system is antisymmetric. -/
theorem IsLocalic.hom_antisymm (hE : E.IsLocalic) {f g : Hom D E} (h : f ≤ g) (h' : g ≤ f) :
    f = g := hE.hom_ext fun b => (h b).antisymm (h' b)

/-- A frame homomorphism gives a continuous map into a localic system. -/
noncomputable def IsLocalic.homOf (hE : E.IsLocalic) (φ : FrameHom E.Ω D.Ω) : Hom D E :=
  (homFrameEquiv D E.Ω).symm φ ⨾ hE.homeoLoc.inv

theorem IsLocalic.homOf_Ω (hE : E.IsLocalic) (φ : FrameHom E.Ω D.Ω) (b : E.Ω) :
    (hE.homOf φ).Ω b = φ b := congrArg φ (hE.homeoLoc.hom_Ω_inv_Ω b)

theorem Hom.andThen_mono {f f' : Hom D E} {g g' : Hom E F} (hf : f ≤ f') (hg : g ≤ g') :
    f ⨾ g ≤ f' ⨾ g' := fun b =>
  (OrderHomClass.mono f.Ω (hg b)).trans (hf (g'.Ω b))

theorem Hom.spec_of_le {f g : Hom D E} (h : f ≤ g) (x : D.pt) : E.Spec (f.pt x) (g.pt x) :=
  fun b hb => (g.sat_iff x b).1 (sat_mono (h b) ((f.sat_iff x b).2 hb))

end Homs

section HomJoin

variable {ι : Type w}

/-- `h` is the join of the continuous maps `f i`, computed on the opens. -/
def IsHomJoin (f : ι → Hom D E) (h : Hom D E) : Prop := ∀ b, h.Ω b = ⨆ i, (f i).Ω b

theorem IsHomJoin.le {f : ι → Hom D E} {h : Hom D E} (H : IsHomJoin f h) (i : ι) : f i ≤ h :=
  fun b => (le_iSup (fun i => (f i).Ω b) i).trans (H b).ge

theorem IsHomJoin.le_of_forall {f : ι → Hom D E} {h k : Hom D E} (H : IsHomJoin f h)
    (hk : ∀ i, f i ≤ k) : h ≤ k := fun b => (H b).le.trans (iSup_le fun i => hk i b)

theorem IsHomJoin.unique (hE : E.IsLocalic) {f : ι → Hom D E} {h k : Hom D E}
    (hh : IsHomJoin f h) (hk : IsHomJoin f k) : h = k :=
  hE.hom_ext fun b => (hh b).trans (hk b).symm

theorem IsHomJoin.of_le {f : ι → Hom D E} {h : Hom D E} (hle : ∀ i, f i ≤ h)
    (H : ∀ b, h.Ω b ≤ ⨆ i, (f i).Ω b) : IsHomJoin f h :=
  fun b => (H b).antisymm (iSup_le fun i => hle i b)

theorem isHomJoin_const [Nonempty ι] (h : Hom D E) : IsHomJoin (fun _ : ι => h) h :=
  fun _ => ciSup_const.symm

/-- Composition preserves joins of maps on the left. -/
theorem IsHomJoin.andThen_left {f : ι → Hom E F} {h : Hom E F} (H : IsHomJoin f h) (g : Hom D E) :
    IsHomJoin (fun i => g ⨾ f i) (g ⨾ h) := fun b =>
  (congrArg g.Ω (H b)).trans (map_iSup g.Ω _)

/-- Composition preserves joins of maps on the right. -/
theorem IsHomJoin.andThen_right {f : ι → Hom D E} {h : Hom D E} (H : IsHomJoin f h)
    (g : Hom E F) : IsHomJoin (fun i => f i ⨾ g) (h ⨾ g) := fun b => H (g.Ω b)

/-- Composition preserves directed joins of maps in both arguments together. -/
theorem IsHomJoin.andThen [Preorder ι] [IsDirectedOrder ι] {f : ι → Hom D E} {g : ι → Hom E F}
    {h : Hom D E} {k : Hom E F} (hf : Monotone f) (hg : Monotone g) (H : IsHomJoin f h)
    (K : IsHomJoin g k) : IsHomJoin (fun i => f i ⨾ g i) (h ⨾ k) :=
  .of_le (fun i => Hom.andThen_mono (H.le i) (K.le i)) fun b => by
    refine ((H.andThen_right k) b).le.trans (iSup_le fun i => ?_)
    refine ((K.andThen_left (f i)) b).le.trans (iSup_le fun j => ?_)
    obtain ⟨m, hi, hj⟩ := exists_ge_ge i j
    exact (Hom.andThen_mono (hf hi) (hg hj) b).trans (le_iSup (fun m => (f m ⨾ g m).Ω b) m)

/-- A join of maps is not changed by restriction to a cofinal part of the index set. -/
theorem IsHomJoin.comp_cofinal [Preorder ι] {κ : Type*} {f : ι → Hom D E} (hf : Monotone f)
    {h : Hom D E} (H : IsHomJoin f h) (e : κ → ι) (he : ∀ i, ∃ j, i ≤ e j) :
    IsHomJoin (fun j => f (e j)) h :=
  .of_le (fun j => H.le (e j)) fun b => (H b).le.trans <| iSup_le fun i =>
    let ⟨j, hj⟩ := he i
    (hf hj b).trans (le_iSup (fun j => (f (e j)).Ω b) j)

variable [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]

/-- Directed joins of continuous maps into a localic system exist. -/
theorem IsLocalic.exists_isHomJoin (hE : E.IsLocalic) {f : ι → Hom D E} (hf : Monotone f) :
    ∃ h, IsHomJoin f h := by
  let φ : FrameHom E.Ω D.Ω :=
    { toFun := fun b => ⨆ i, (f i).Ω b
      map_top' := by simp
      map_inf' := fun a b => by
        rw [iSup_inf_iSup]
        refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun p => ?_)
        · rw [map_inf]
          exact le_iSup (fun p : ι × ι => (f p.1).Ω a ⊓ (f p.2).Ω b) (i, i)
        · obtain ⟨m, h1, h2⟩ := exists_ge_ge p.1 p.2
          refine (inf_le_inf (hf h1 a) (hf h2 b)).trans ?_
          rw [← map_inf]
          exact le_iSup (fun i => (f i).Ω (a ⊓ b)) m
      map_sSup' := fun S => by
        simp only [map_sSup, sSup_image]
        rw [iSup_comm]
        exact iSup_congr fun _ => iSup_comm }
  exact ⟨hE.homOf φ, hE.homOf_Ω φ⟩

omit [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] in
/-- The points of a join of maps. -/
theorem IsHomJoin.sat_iff {f : ι → Hom D E} {h : Hom D E} (H : IsHomJoin f h) {x : D.pt}
    {b : E.Ω} : E.sat (h.pt x) b ↔ ∃ i, E.sat ((f i).pt x) b := by
  rw [← h.sat_iff, H b, iSup, sat_sSup, Set.exists_range_iff]
  exact exists_congr fun i => (f i).sat_iff x b

omit [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] in
/-- For maps out of a spatial system, joins can be recognized on the points. -/
theorem IsSpatial.isHomJoin (hD : D.IsSpatial) {f : ι → Hom D E} {h : Hom D E}
    (H : ∀ x b, E.sat (h.pt x) b ↔ ∃ i, E.sat ((f i).pt x) b) : IsHomJoin f h := fun b =>
  hD.ext fun x => by
    rw [h.sat_iff, H, iSup, sat_sSup, Set.exists_range_iff]
    exact exists_congr fun i => ((f i).sat_iff x b).symm

end HomJoin

section EP

/-- Exercise 7: `(i, p)` is an embedding-projection pair between `D` and `E`. Then `i` is called a
reflective embedding, with reflector `p`. -/
structure IsEP (i : Hom D E) (p : Hom E D) : Prop where
  emb_proj : i ⨾ p = Hom.id D
  proj_emb : p ⨾ i ≤ Hom.id E

section Retract

variable {i : Hom D E} {p : Hom E D} (h : i ⨾ p = Hom.id D)

include h

theorem proj_pt_emb_pt (x : D.pt) : p.pt (i.pt x) = x := congrFun (congrArg Hom.pt h) x

theorem emb_Ω_proj_Ω (a : D.Ω) : i.Ω (p.Ω a) = a := DFunLike.congr_fun (congrArg Hom.Ω h) a

/-- Exercise 7: a retract of a spatial system is spatial. -/
theorem IsSpatial.of_retract (hE : E.IsSpatial) : D.IsSpatial := isSpatial_of_le fun a b hab => by
  rw [← emb_Ω_proj_Ω h a, ← emb_Ω_proj_Ω h b]
  exact OrderHomClass.mono i.Ω (hE.le_of_forall_sat fun y hy =>
    (p.sat_iff y b).2 (hab _ ((p.sat_iff y a).1 hy)))

/-- Exercise 7: a retract of a locale is a locale. -/
theorem IsLocalic.of_retract (hE : E.IsLocalic) : D.IsLocalic := by
  rw [isLocalic_iff_bijective] at hE ⊢
  constructor
  · intro x y hxy
    have : i.pt x = i.pt y := hE.1 (DFunLike.ext _ _ fun b => propext <| by
      rw [← i.sat_iff, ← i.sat_iff, hxy])
    rw [← proj_pt_emb_pt h x, this, proj_pt_emb_pt h]
  · intro φ
    obtain ⟨y, hy⟩ := hE.2 (φ.comp i.Ω)
    refine ⟨p.pt y, DFunLike.ext _ _ fun a => propext ?_⟩
    rw [← p.sat_iff, hy]
    change φ (i.Ω (p.Ω a)) ↔ _
    rw [emb_Ω_proj_Ω h]

end Retract

theorem IsEP.refl (D : TopSystem.{u, v}) : IsEP (Hom.id D) (Hom.id D) := ⟨rfl, le_rfl⟩

/-- A homeomorphism is a reflective embedding. -/
theorem Homeo.isEP (h : Homeo D E) : IsEP h.hom h.inv := ⟨h.hom_inv, h.inv_hom.le⟩

variable {i : Hom D E} {p : Hom E D}

/-- Exercise 7: reflective embeddings compose. -/
theorem IsEP.trans (h : IsEP i p) {j : Hom E F} {q : Hom F E} (h' : IsEP j q) :
    IsEP (i ⨾ j) (q ⨾ p) := by
  constructor
  · calc (i ⨾ j) ⨾ (q ⨾ p) = i ⨾ (j ⨾ q) ⨾ p := rfl
      _ = i ⨾ p := by rw [h'.emb_proj]; rfl
      _ = Hom.id D := h.emb_proj
  · exact (show (q ⨾ (p ⨾ i)) ⨾ j ≤ (q ⨾ Hom.id E) ⨾ j from
      Hom.andThen_mono (Hom.andThen_mono le_rfl h.proj_emb) le_rfl).trans h'.proj_emb

namespace IsEP

variable (h : IsEP i p)

include h

theorem pt_emb_injective : Function.Injective i.pt :=
  Function.LeftInverse.injective (proj_pt_emb_pt h.emb_proj)

theorem pt_proj_surjective : Function.Surjective p.pt :=
  Function.RightInverse.surjective (proj_pt_emb_pt h.emb_proj)

theorem Ω_proj_injective : Function.Injective p.Ω :=
  Function.LeftInverse.injective (emb_Ω_proj_Ω h.emb_proj)

theorem Ω_emb_surjective : Function.Surjective i.Ω :=
  Function.RightInverse.surjective (emb_Ω_proj_Ω h.emb_proj)

/-- Exercise 7: `Ωp` is left adjoint to `Ωi`. -/
theorem Ω_adjoint (a : D.Ω) (b : E.Ω) : p.Ω a ≤ b ↔ a ≤ i.Ω b := by
  constructor
  · intro hab
    rw [← emb_Ω_proj_Ω h.emb_proj a]
    exact OrderHomClass.mono i.Ω hab
  · exact fun hab => (OrderHomClass.mono p.Ω hab).trans (h.proj_emb b)

theorem spec_emb_proj (y : E.pt) : E.Spec (i.pt (p.pt y)) y := Hom.spec_of_le h.proj_emb y

/-- Exercise 7: `pt i` is left adjoint to `pt p`. -/
theorem pt_adjoint (x : D.pt) (y : E.pt) : E.Spec (i.pt x) y ↔ D.Spec x (p.pt y) := by
  constructor
  · intro hxy
    have := p.spec_pt hxy
    rwa [proj_pt_emb_pt h.emb_proj] at this
  · exact fun hxy => (i.spec_pt hxy).trans (h.spec_emb_proj y)

theorem spec_emb_iff (x x' : D.pt) : E.Spec (i.pt x) (i.pt x') ↔ D.Spec x x' := by
  rw [h.pt_adjoint, proj_pt_emb_pt h.emb_proj]

theorem Ω_proj_le_iff (a a' : D.Ω) : p.Ω a ≤ p.Ω a' ↔ a ≤ a' := by
  rw [h.Ω_adjoint, emb_Ω_proj_Ω h.emb_proj]

/-- Exercise 7: into a `T₀` system there is at most one reflector for a given embedding. -/
theorem proj_unique (hD : T0Space D.pt) {p' : Hom E D} (h' : IsEP i p') : p = p' :=
  Hom.ext
    (funext fun y => t0Space_iff.1 hD _ _
      ((h'.pt_adjoint _ y).1 (h.spec_emb_proj y)) ((h.pt_adjoint _ y).1 (h'.spec_emb_proj y)))
    (FrameHom.ext fun _ => le_antisymm ((h.Ω_adjoint _ _).2 ((h'.Ω_adjoint _ _).1 le_rfl))
      ((h'.Ω_adjoint _ _).2 ((h.Ω_adjoint _ _).1 le_rfl)))

/-- Exercise 7: into a `T₀` system there is at most one embedding with a given reflector. -/
theorem emb_unique (hE : T0Space E.pt) {i' : Hom D E} (h' : IsEP i' p) : i = i' :=
  Hom.ext
    (funext fun x => t0Space_iff.1 hE _ _
      ((h.pt_adjoint x _).2 ((h'.pt_adjoint x _).1 (.refl _)))
      ((h'.pt_adjoint x _).2 ((h.pt_adjoint x _).1 (.refl _))))
    (FrameHom.ext fun _ => le_antisymm ((h'.Ω_adjoint _ _).1 ((h.Ω_adjoint _ _).2 le_rfl))
      ((h.Ω_adjoint _ _).1 ((h'.Ω_adjoint _ _).2 le_rfl)))

/-- Exercise 7: `Ωp` preserves compactness. -/
theorem isCompactElement_Ω_proj {a : D.Ω} (ha : IsCompactElement a) :
    IsCompactElement (p.Ω a) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at ha ⊢
  intro S hne hd hS
  obtain ⟨_, ⟨s, hs, rfl⟩, h'⟩ := ha (i.Ω '' S) (hne.image _)
    (hd.image_of_monotone (OrderHomClass.mono i.Ω)) (by
      rw [← map_sSup]
      exact (h.Ω_adjoint _ _).1 hS)
  exact ⟨s, hs, (h.Ω_adjoint _ _).2 h'⟩

/-- `Ωp` preserves complete coprimeness. -/
theorem isCompletelyCoprime_Ω_proj {a : D.Ω} (ha : IsCompletelyCoprime a) :
    IsCompletelyCoprime (p.Ω a) := ha.of_adjoint h.Ω_adjoint

/-- Exercise 7: `pt i` preserves compactness, if `E` is a locale. -/
theorem isCompactElement_pt_emb (hE : E.IsLocalic) {x : D.pt}
    (hx : @IsCompactElement D.pt D.specPreorder x) :
    @IsCompactElement E.pt E.specPreorder (i.pt x) := by
  intro S y hne hd hS hxy
  have hS' : E.IsDisjunction S y := (hE.isJoin_iff_isDisjunction hne hd).1 hS
  have hd' : DirectedOn D.Spec (p.pt '' S) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, h1, h2⟩ := hd s hs t ht
    exact ⟨_, ⟨r, hr, rfl⟩, p.spec_pt h1, p.spec_pt h2⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, h'⟩ := hx (p.pt '' S) (p.pt y) (hne.image _) hd'
    (hS'.image p).isJoin ((h.pt_adjoint _ _).1 hxy)
  exact ⟨s, hs, (h.pt_adjoint _ _).2 h'⟩

/-- The projection of a bottom is a bottom. -/
theorem isBottom_proj {y : E.pt} (hy : E.IsBottom y) : D.IsBottom (p.pt y) := fun a => by
  rw [← p.sat_iff, hy]
  exact ⟨fun h' => h.Ω_proj_injective (h'.trans (map_top p.Ω).symm), fun h' => by rw [h', map_top]⟩

end IsEP

end EP

section LiftMap

theorem liftMap_mono {f g : Hom D E} (h : f ≤ g) : liftMap f ≤ liftMap g :=
  fun U => ⟨le_rfl, h U.1.2⟩

theorem liftMap_Ω_liftOpen (f : Hom D E) (b : E.Ω) :
    (liftMap f).Ω (liftOpen b) = liftOpen (f.Ω b) := rfl

/-- Lifting preserves embedding-projection pairs. -/
theorem IsEP.lift {i : Hom D E} {p : Hom E D} (h : IsEP i p) : IsEP (liftMap i) (liftMap p) where
  emb_proj := by rw [← liftMap_comp, h.emb_proj, liftMap_id]
  proj_emb := by
    rw [← liftMap_comp, ← liftMap_id]
    exact liftMap_mono h.proj_emb

/-- Lifting preserves joins of nonempty families of maps. -/
theorem IsHomJoin.liftMap {ι : Type w} [Nonempty ι] {f : ι → Hom D E} {h : Hom D E}
    (H : IsHomJoin f h) : IsHomJoin (fun i => TopSystem.liftMap (f i)) (TopSystem.liftMap h) :=
  .of_le (fun i => liftMap_mono (H.le i)) fun U => by
    rcases eq_top_or_liftOpen U with rfl | ⟨b, rfl⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact le_iSup_of_le i (by rw [map_top, map_top])
    · rw [liftMap_Ω_liftOpen, H b, iSup, liftOpen_sSup]
      refine sSup_le ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact le_iSup (fun i => (TopSystem.liftMap (f i)).Ω (liftOpen b)) i

end LiftMap

section ProdMap

/-- The product of two continuous maps. -/
def prodMap (f : Hom D E) (g : Hom F G) : Hom (prod D F) (prod E G) :=
  prodLift (fst D F ⨾ f) (snd D F ⨾ g)

@[simp] theorem prodMap_pt (f : Hom D E) (g : Hom F G) (x : D.pt) (y : F.pt) :
    (prodMap f g).pt (x, y) = (f.pt x, g.pt y) := rfl

theorem prodMap_Ω_tmul (f : Hom D E) (g : Hom F G) (a : E.Ω) (b : G.Ω) :
    (prodMap f g).Ω (tmul a b) = (tmul (f.Ω a) (g.Ω b) : (prod D F).Ω) := by
  refine (tensorLift_tmul _ _ a b).trans ?_
  exact (tmul_eq_inf (f.Ω a) (g.Ω b)).symm

theorem prodMap_fst (f : Hom D E) (g : Hom F G) :
    prodMap f g ⨾ fst E G = fst D F ⨾ f := prodLift_fst _ _

theorem prodMap_snd (f : Hom D E) (g : Hom F G) :
    prodMap f g ⨾ snd E G = snd D F ⨾ g := prodLift_snd _ _

theorem prodMap_id : prodMap (Hom.id D) (Hom.id F) = Hom.id (prod D F) :=
  prod_hom_ext (prodMap_fst _ _) (prodMap_snd _ _)

/-- The opens of a product are joins of rectangles, so maps are compared on rectangles. -/
theorem prod_hom_le_iff {h k : Hom D (prod E G)} :
    h ≤ k ↔ ∀ a b, h.Ω (tmul a b) ≤ k.Ω (tmul a b) := by
  refine ⟨fun H a b => H _, fun H (U : Tensor E.Ω G.Ω) => ?_⟩
  let φ : FrameHom (Tensor E.Ω G.Ω) D.Ω := h.Ω
  let ψ : FrameHom (Tensor E.Ω G.Ω) D.Ω := k.Ω
  change φ U ≤ ψ U
  rw [← iSup_tmul_le U, map_iSup, map_iSup]
  exact iSup_mono fun p => H _ _

theorem prodMap_mono {f f' : Hom D E} {g g' : Hom F G} (hf : f ≤ f') (hg : g ≤ g') :
    prodMap f g ≤ prodMap f' g' := prod_hom_le_iff.2 fun a b => by
  rw [prodMap_Ω_tmul, prodMap_Ω_tmul]
  exact tmul_mono (hf a) (hg b)

theorem prodMap_comp {D' : TopSystem.{u₄, v₄}} {F' : TopSystem.{u₅, v₅}} (f : Hom D D')
    (f' : Hom D' E) (g : Hom F F') (g' : Hom F' G) :
    prodMap (f ⨾ f') (g ⨾ g') = prodMap f g ⨾ prodMap f' g' :=
  prod_hom_ext
    ((prodMap_fst _ _).trans <| ((congrArg (prodMap f g ⨾ ·) (prodMap_fst f' g')).trans
      (congrArg (· ⨾ f') (prodMap_fst f g))).symm)
    ((prodMap_snd _ _).trans <| ((congrArg (prodMap f g ⨾ ·) (prodMap_snd f' g')).trans
      (congrArg (· ⨾ g') (prodMap_snd f g))).symm)

/-- Exercise 8: products preserve embedding-projection pairs. -/
theorem IsEP.prod {i : Hom D E} {p : Hom E D} (h : IsEP i p) {j : Hom F G} {q : Hom G F}
    (h' : IsEP j q) : IsEP (prodMap i j) (prodMap p q) where
  emb_proj := by rw [← prodMap_comp, h.emb_proj, h'.emb_proj, prodMap_id]
  proj_emb := by
    rw [← prodMap_comp, ← prodMap_id]
    exact prodMap_mono h.proj_emb h'.proj_emb

/-- Products preserve directed joins of maps. -/
theorem IsHomJoin.prodMap {ι : Type w} [Preorder ι] [IsDirectedOrder ι] {f : ι → Hom D E}
    {g : ι → Hom F G} {h : Hom D E} {k : Hom F G} (hf : Monotone f) (hg : Monotone g)
    (H : IsHomJoin f h) (K : IsHomJoin g k) :
    IsHomJoin (fun i => TopSystem.prodMap (f i) (g i)) (TopSystem.prodMap h k) :=
  .of_le (fun i => prodMap_mono (H.le i) (K.le i)) fun (U : Tensor E.Ω G.Ω) => by
    let φ : FrameHom (Tensor E.Ω G.Ω) (Tensor D.Ω F.Ω) := (TopSystem.prodMap h k).Ω
    let ψ (i : ι) : FrameHom (Tensor E.Ω G.Ω) (Tensor D.Ω F.Ω) := (TopSystem.prodMap (f i) (g i)).Ω
    change φ U ≤ ⨆ i, ψ i U
    conv_lhs => rw [← iSup_tmul_le U, map_iSup]
    refine iSup_le fun p => ?_
    have h1 : φ (tmul p.1.1 p.1.2) = tmul (h.Ω p.1.1) (k.Ω p.1.2) := prodMap_Ω_tmul _ _ _ _
    rw [h1, H, K, iSup, iSup, sSup_tmul]
    refine iSup₂_le ?_
    rintro _ ⟨i, rfl⟩
    rw [tmul_sSup]
    refine iSup₂_le ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨m, hi, hj⟩ := exists_ge_ge i j
    refine le_iSup_of_le m ((tmul_mono (hf hi _) (hg hj _)).trans ?_)
    have h2 : ψ m (tmul p.1.1 p.1.2) = tmul ((f m).Ω p.1.1) ((g m).Ω p.1.2) :=
      prodMap_Ω_tmul _ _ _ _
    exact h2.ge.trans (OrderHomClass.mono (ψ m) p.2)

end ProdMap

section AddMap

/-- The disjoint sum of two continuous maps. -/
def addMap (f : Hom D E) (g : Hom F G) : Hom (add D F) (add E G) :=
  addDesc (f ⨾ addInl E G) (g ⨾ addInr E G)

theorem addMap_id : addMap (Hom.id D) (Hom.id F) = Hom.id (add D F) :=
  Hom.ext (funext fun x => by cases x <;> rfl) rfl

theorem addMap_mono {f f' : Hom D E} {g g' : Hom F G} (hf : f ≤ f') (hg : g ≤ g') :
    addMap f g ≤ addMap f' g' := fun U =>
  show ((f.Ω U.1, g.Ω U.2) : D.Ω × F.Ω) ≤ (f'.Ω U.1, g'.Ω U.2) from ⟨hf _, hg _⟩

theorem addMap_comp {D' : TopSystem.{u₄, v₄}} {F' : TopSystem.{u₅, v₅}} (f : Hom D D')
    (f' : Hom D' E) (g : Hom F F') (g' : Hom F' G) :
    addMap (f ⨾ f') (g ⨾ g') = addMap f g ⨾ addMap f' g' :=
  Hom.ext (funext fun x => by cases x <;> rfl) rfl

/-- Exercise 8: disjoint sums preserve embedding-projection pairs. -/
theorem IsEP.add {i : Hom D E} {p : Hom E D} (h : IsEP i p) {j : Hom F G} {q : Hom G F}
    (h' : IsEP j q) : IsEP (addMap i j) (addMap p q) where
  emb_proj := by rw [← addMap_comp, h.emb_proj, h'.emb_proj, addMap_id]
  proj_emb := by
    rw [← addMap_comp, ← addMap_id]
    exact addMap_mono h.proj_emb h'.proj_emb

/-- Disjoint sums preserve joins of maps. -/
theorem IsHomJoin.addMap {ι : Type w} {f : ι → Hom D E} {g : ι → Hom F G} {h : Hom D E}
    {k : Hom F G} (H : IsHomJoin f h) (K : IsHomJoin g k) :
    IsHomJoin (fun i => TopSystem.addMap (f i) (g i)) (TopSystem.addMap h k) :=
  fun (U : E.Ω × G.Ω) => by
    change ((h.Ω U.1, k.Ω U.2) : D.Ω × F.Ω) = ⨆ i, (((f i).Ω U.1, (g i).Ω U.2) : D.Ω × F.Ω)
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_iSup]
      exact H _
    · rw [Prod.snd_iSup]
      exact K _

end AddMap

section FunMap

/-- Exercise 8: maps `p` from `E` to `D` and `i` from `F` to `G` act on function spaces, sending
`f` to `p ⨾ f ⨾ i`. -/
def funMap (p : Hom E D) (i : Hom F G) : Hom (funSpace D F) (funSpace E G) :=
  letI := homPointwiseTopology D F
  homOfIsOpen (E := funSpace E G) (fun f : Hom D F => p ⨾ f ⨾ i) fun U => by
    let _ := homPointwiseTopology E G
    let W : Opens (Hom E G) := U
    refine Continuous.isOpen_preimage (f := fun f : Hom D F => (p ⨾ f ⨾ i : Hom E G))
      (continuous_generateFrom_iff.2 ?_) _ W.isOpen
    rintro _ ⟨x, b, rfl⟩
    refine isOpen_generateFrom_of_mem ⟨p.pt x, i.Ω b, Set.ext fun f => ?_⟩
    exact (i.sat_iff _ b).symm

@[simp] theorem funMap_pt (p : Hom E D) (i : Hom F G) (f : Hom D F) :
    (funMap p i).pt f = p ⨾ f ⨾ i := rfl

theorem funSpace_hom_ext {H : TopSystem.{u₁, v₁}} {f g : Hom (funSpace D E) H}
    (h : ∀ k : Hom D E, f.pt k = g.pt k) : f = g :=
  letI := homPointwiseTopology D E
  hom_ofSpace_ext (funext h)

theorem funMap_id : funMap (Hom.id D) (Hom.id F) = Hom.id (funSpace D F) := by
  let _ := homPointwiseTopology D F
  exact hom_ofSpace_ext (E := funSpace D F) rfl

theorem funMap_comp {D' : TopSystem.{u₄, v₄}} {F' : TopSystem.{u₅, v₅}} (p : Hom D' D)
    (p' : Hom E D') (i : Hom F F') (i' : Hom F' G) :
    funMap (p' ⨾ p) (i ⨾ i') = funMap p i ⨾ funMap p' i' := by
  let _ := homPointwiseTopology D F
  exact hom_ofSpace_ext (E := funSpace E G) rfl

theorem funMap_mono {p p' : Hom E D} {i i' : Hom F G} (hp : p ≤ p') (hi : i ≤ i') :
    funMap p i ≤ funMap p' i' :=
  (hom_le_iff_spec isSpatial_funSpace).2 fun f => spec_funSpace_iff.2 fun x =>
    Hom.spec_of_le (Hom.andThen_mono (Hom.andThen_mono hp (le_refl (α := Hom D F) f)) hi) x

/-- Exercise 8: function spaces preserve embedding-projection pairs; the embedding sends `f` to
`p ⨾ f ⨾ j`. No spatiality is needed for the pointwise topology. -/
theorem IsEP.funSpace {i : Hom D E} {p : Hom E D} (h : IsEP i p) {j : Hom F G} {q : Hom G F}
    (h' : IsEP j q) : IsEP (funMap p j) (funMap i q) where
  emb_proj := by rw [← funMap_comp, h.emb_proj, h'.emb_proj, funMap_id]
  proj_emb := by
    rw [← funMap_comp, ← funMap_id]
    exact funMap_mono h.proj_emb h'.proj_emb

/-- Exercise 16, last part: the action on function spaces preserves directed joins of maps. -/
theorem IsHomJoin.funMap {ι : Type w} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    {p : ι → Hom E D} {i : ι → Hom F G} {p' : Hom E D} {i' : Hom F G} (hp : Monotone p)
    (hi : Monotone i) (P : IsHomJoin p p') (I : IsHomJoin i i') :
    IsHomJoin (fun m => TopSystem.funMap (p m) (i m)) (TopSystem.funMap p' i') := by
  classical
  refine isSpatial_funSpace.isHomJoin fun f U => ⟨fun hU => ?_, fun ⟨m, hm⟩ =>
    Hom.spec_of_le (funMap_mono (P.le m) (I.le m)) f U hm⟩
  have hf : Monotone fun m => (p m ⨾ f ⨾ i m : Hom E G) := fun a b h =>
    Hom.andThen_mono (Hom.andThen_mono (hp h) (le_refl (α := Hom D F) f)) (hi h)
  have hJ : IsHomJoin (fun m => (p m ⨾ f ⨾ i m : Hom E G)) (p' ⨾ f ⨾ i') :=
    (P.andThen_right f).andThen
      (fun a b h => Hom.andThen_mono (hp h) (le_refl (α := Hom D F) f)) hi I
  obtain ⟨T, hT, hfT⟩ := exists_inf_le_funSpace (γ := fun p : E.pt × G.Ω => ptOpen p.1 p.2)
    (fun x b f hf => ⟨{(x, b)}, by rwa [Finset.inf_singleton], by rw [Finset.inf_singleton]⟩) hU
  have H (T : Finset (E.pt × G.Ω)) (h : ∀ g ∈ T, G.sat ((p' ⨾ f ⨾ i').pt g.1) g.2) :
      ∃ m, ∀ g ∈ T, G.sat ((p m ⨾ f ⨾ i m).pt g.1) g.2 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | insert g T _ ih =>
      obtain ⟨m, hm⟩ := ih fun g hg => h g (Finset.mem_insert_of_mem hg)
      obtain ⟨n, hn⟩ := hJ.sat_iff.1 (h g (Finset.mem_insert_self _ _))
      obtain ⟨k, hk, hk'⟩ := exists_ge_ge m n
      refine ⟨k, fun g' hg' => ?_⟩
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact Hom.spec_of_le (hf hk') _ _ hn
      · exact Hom.spec_of_le (hf hk) _ _ (hm g' hg')
  obtain ⟨m, hm⟩ := H T (sat_inf_iff.1 hfT)
  exact ⟨m, sat_mono hT (sat_inf_iff.2 hm)⟩

end FunMap

end TopologyViaLogic.TopSystem
