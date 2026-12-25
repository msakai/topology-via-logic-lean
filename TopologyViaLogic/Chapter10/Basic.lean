module

public import TopologyViaLogic.Chapter9.StoneSpace

/-!
# Tools for Chapter 10

* `subFrame`: the frame structure on a subset closed under finite meets and all joins.
* `isPresentedBy_of_points`: to show that a frame has a given coherent presentation, it suffices to
  compare points. This replaces the repeated constructions of inverse homomorphisms in the proofs
  of Sections 10.3 to 10.5.
* `SublatticeRel`: the relation schemes saying that finite joins and non-empty finite meets are
  preserved; these are common to all the presentations of the chapter.
-/

@[expose] public section

open Order Order.Ideal

universe u v w u₁ v₁

namespace TopologyViaLogic

section SubFrame

variable {B : Type v} [Frame B]

/-- A subset closed under finite meets and all joins is a frame. -/
@[instance_reducible]
def subFrame (S : Set B) (top : ⊤ ∈ S) (inf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S)
    (sup : ∀ T ⊆ S, sSup T ∈ S) : Frame S :=
  let _ : SupSet S := ⟨fun T => ⟨sSup (Subtype.val '' T), sup _ (by
    rintro _ ⟨x, _, rfl⟩
    exact x.2)⟩⟩
  have hlub (T : Set S) : IsLUB T (sSup T) :=
    ⟨fun x hx => le_sSup (α := B) ⟨x, hx, rfl⟩, fun y hy => sSup_le (α := B) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hy hx)⟩
  let L : CompleteLattice S :=
    { completeLatticeOfSup S hlub with
      top := ⟨⊤, top⟩
      le_top := fun x => le_top (a := x.1)
      inf := fun x y => ⟨x.1 ⊓ y.1, inf _ x.2 _ y.2⟩
      inf_le_left := fun x y => inf_le_left (a := x.1) (b := y.1)
      inf_le_right := fun x y => inf_le_right (a := x.1) (b := y.1)
      le_inf := fun x y z h h' =>
        (le_inf (show x.1 ≤ y.1 from h) (show x.1 ≤ z.1 from h') : x.1 ≤ y.1 ⊓ z.1) }
  .ofMinimalAxioms
    { L with
      inf_sSup_le_iSup_inf := fun x T => by
        change x.1 ⊓ sSup (Subtype.val '' T) ≤ (⨆ y ∈ T, x ⊓ y : S).1
        rw [inf_sSup_eq]
        refine iSup₂_le ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (le_iSup₂ (f := fun (y : S) (_ : y ∈ T) => x ⊓ y) y hy : x ⊓ y ≤ _) }

/-- The inclusion of a subframe. -/
def subFrameIncl (S : Set B) (top : ⊤ ∈ S) (inf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S)
    (sup : ∀ T ⊆ S, sSup T ∈ S) :
    letI := subFrame S top inf sup
    FrameHom S B :=
  letI := subFrame S top inf sup
  { toFun := Subtype.val
    map_top' := rfl
    map_inf' := fun _ _ => rfl
    map_sSup' := fun _ => rfl }

end SubFrame

section ProdFrame

variable {A : Type u} {B : Type v} [Frame A] [Frame B]

/-- The first projection of a product of frames. -/
def fstFrameHom (A : Type u) (B : Type v) [Frame A] [Frame B] : FrameHom (A × B) A where
  toFun := Prod.fst
  map_top' := rfl
  map_inf' _ _ := rfl
  map_sSup' _ := rfl

/-- The second projection of a product of frames. -/
def sndFrameHom (A : Type u) (B : Type v) [Frame A] [Frame B] : FrameHom (A × B) B where
  toFun := Prod.snd
  map_top' := rfl
  map_inf' _ _ := rfl
  map_sSup' _ := rfl

end ProdFrame

section Adjoint

variable {A : Type u} {B : Type v} [Frame A] [Frame B] {l : A → B} {r : FrameHom B A}

/-- A left adjoint of a frame homomorphism preserves joins. -/
theorem sSup_of_adjoint (h : ∀ a b, l a ≤ b ↔ a ≤ r b) (S : Set A) :
    l (sSup S) = sSup (l '' S) := by
  apply le_antisymm
  · exact (h _ _).2 (sSup_le fun a ha => (h _ _).1 (le_sSup ⟨a, ha, rfl⟩))
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (h _ _).2 ((le_sSup ha).trans ((h _ _).1 le_rfl))

/-- A left adjoint of a frame homomorphism preserves complete coprimeness. -/
theorem IsCompletelyCoprime.of_adjoint (h : ∀ a b, l a ≤ b ↔ a ≤ r b) {a : A}
    (ha : IsCompletelyCoprime a) : IsCompletelyCoprime (l a) := fun S hS => by
  rw [h, map_sSup] at hS
  obtain ⟨_, ⟨s, hs, rfl⟩, hle⟩ := ha _ hS
  exact ⟨s, hs, (h _ _).2 hle⟩

/-- A left adjoint of a frame homomorphism preserves finite coprime decompositions. -/
theorem exists_coprimes_of_adjoint (h : ∀ a b, l a ≤ b ↔ a ≤ r b) {a : A}
    (ha : ∃ S : Finset A, (∀ p ∈ S, IsCompletelyCoprime p) ∧ S.sup id = a) :
    ∃ T : Finset B, (∀ p ∈ T, ∃ q, IsCompletelyCoprime q ∧ l q = p) ∧ T.sup id = l a := by
  classical
  obtain ⟨S, hS, rfl⟩ := ha
  refine ⟨S.image l, fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨q, hS q hq, rfl⟩
  · rw [Finset.sup_id_eq_sSup, Finset.sup_id_eq_sSup, sSup_of_adjoint h, Finset.coe_image]

end Adjoint

section Relations

variable {K : Type u} [DistribLattice K] [BoundedOrder K] {G : Type v}

/-- The relations saying that `ι : K → G` preserves finite joins and non-empty finite meets. -/
inductive SublatticeRel (ι : K → G) : FreeFrame G → FreeFrame G → Prop
  | bot : SublatticeRel ι (.of (ι ⊥)) ⊥
  | mono (x y : K) (h : x ≤ y) : SublatticeRel ι (.of (ι x)) (.of (ι y))
  | inf (x y : K) : SublatticeRel ι (.of (ι x) ⊓ .of (ι y)) (.of (ι (x ⊓ y)))
  | sup (x y : K) : SublatticeRel ι (.of (ι (x ⊔ y))) (.of (ι x) ⊔ .of (ι y))

theorem isCoherentRel_sublatticeRel {ι : K → G} : IsCoherentRel (SublatticeRel ι) := by
  rintro _ _ (_ | _ | _ | _)
  exacts [⟨.of _, .bot⟩, ⟨.of _, .of _⟩, ⟨.inf (.of _) (.of _), .of _⟩,
    ⟨.of _, .sup (.of _) (.of _)⟩]

theorem validates_sublatticeRel_iff {ι : K → G} {A : Type w} [Frame A] {φ : G → A} :
    Validates (SublatticeRel ι) φ ↔ φ (ι ⊥) = ⊥ ∧
      (∀ x y, φ (ι (x ⊓ y)) = φ (ι x) ⊓ φ (ι y)) ∧
      ∀ x y, φ (ι (x ⊔ y)) = φ (ι x) ⊔ φ (ι y) := by
  constructor
  · intro h
    have mono {x y : K} (hxy : x ≤ y) : φ (ι x) ≤ φ (ι y) := by simpa using h _ _ (.mono x y hxy)
    refine ⟨le_bot_iff.1 (by simpa using h _ _ .bot), fun x y => ?_, fun x y => ?_⟩
    · exact le_antisymm (le_inf (mono inf_le_left) (mono inf_le_right))
        (by simpa using h _ _ (.inf x y))
    · exact le_antisymm (by simpa using h _ _ (.sup x y))
        (sup_le (mono le_sup_left) (mono le_sup_right))
  · rintro ⟨hb, hi, hs⟩ _ _ (_ | ⟨x, y, h⟩ | _ | _)
    · simp [hb]
    · simpa using inf_eq_left.1 ((hi x y).symm.trans (by rw [inf_eq_left.2 h]))
    · simp [hi]
    · simp [hs]

end Relations

section Presentation

namespace TopSystem

variable {D : TopSystem.{u, v}} {G : Type w} {R : FreeFrame G → FreeFrame G → Prop}
  {γ : G → D.Ω}

theorem isSpatial_of_le (h : ∀ U V : D.Ω, (∀ x, D.sat x U → D.sat x V) → U ≤ V) : D.IsSpatial :=
  ((isSpatial_tfae D).out 1 3).2 h

/-- In a spatial system, relations can be checked at each point. -/
theorem IsSpatial.validates (hD : D.IsSpatial)
    (h : ∀ x, Validates R fun g => (D.sat x (γ g) : Prop)) : Validates R γ := by
  intro a b hab
  refine hD.le_of_forall_sat fun x => ?_
  have key (c : FreeFrame G) :
      D.sat x (FreeFrame.lift γ c) = FreeFrame.lift (fun g => (D.sat x (γ g) : Prop)) c :=
    DFunLike.congr_fun (FreeFrame.hom_ext (h := (D.sat x).comp (FreeFrame.lift γ))
      (k := FreeFrame.lift fun g => (D.sat x (γ g) : Prop)) fun g => by
        rw [FreeFrame.lift_of]
        exact congrArg (D.sat x) (FreeFrame.lift_of γ g)) c
  rw [key, key]
  exact h x a b hab

/-- To find opens as joins of finite meets of generators, it suffices to look at points. -/
theorem IsSpatial.exists_eq_sSup (hD : D.IsSpatial) {a : D.Ω}
    (h : ∀ x, D.sat x a → ∃ T : Finset G, T.inf γ ≤ a ∧ D.sat x (T.inf γ)) :
    ∃ 𝒮 : Set (Finset G), a = sSup ((fun T => T.inf γ) '' 𝒮) := by
  refine ⟨{T | T.inf γ ≤ a}, le_antisymm (hD.le_of_forall_sat fun x hx => ?_) (sSup_le ?_)⟩
  · obtain ⟨T, hT, hxT⟩ := h x hx
    exact (sat_sSup _).2 ⟨_, ⟨T, hT, rfl⟩, hxT⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact hT

theorem exists_inf_of_mem {a : D.Ω} {x : D.pt} (g : G) (h : γ g ≤ a) (hx : D.sat x (γ g)) :
    ∃ T : Finset G, T.inf γ ≤ a ∧ D.sat x (T.inf γ) :=
  ⟨{g}, by rwa [Finset.inf_singleton], by rwa [Finset.inf_singleton]⟩

theorem exists_inf_of_pair {a : D.Ω} {x : D.pt} (g g' : G) (h : γ g ⊓ γ g' ≤ a)
    (hx : D.sat x (γ g)) (hx' : D.sat x (γ g')) :
    ∃ T : Finset G, T.inf γ ≤ a ∧ D.sat x (T.inf γ) := by
  classical
  refine ⟨{g, g'}, ?_, ?_⟩
  · rwa [Finset.inf_insert, Finset.inf_singleton]
  · rw [Finset.inf_insert, Finset.inf_singleton]
    exact sat_inf.2 ⟨hx, hx'⟩

/-- A coherent presentation can be verified on points: every model of the relations in `2` must come
from a point of `D`. -/
theorem isPresentedBy_of_points (hR : IsCoherentRel R) (hv : Validates R γ)
    (hpt : ∀ φ : G → Prop, Validates R φ → ∃ x : D.pt, ∀ g, D.sat x (γ g) ↔ φ g)
    (hgen : ∀ a, ∃ 𝒮 : Set (Finset G), a = sSup ((fun T => T.inf γ) '' 𝒮)) :
    IsPresentedBy R γ := by
  have := hR.isCoherentFrame
  have hs : (ofFrame (Fr R)).IsSpatial :=
    IsSpectral.isSpatial ⟨isLocalic_ofFrame _, hR.isCoherentFrame⟩
  have key (u v : Fr R) (h : Fr.lift γ hv u ≤ Fr.lift γ hv v) : u ≤ v := by
    refine hs.le_of_forall_sat (D := ofFrame (Fr R)) fun (z : FrameHom (Fr R) Prop) hz => ?_
    obtain ⟨x, hx⟩ := hpt (fun g => z (Fr.of R g)) ((Fr.homEquiv R Prop z).2)
    have hzx : z = (D.sat x).comp (Fr.lift γ hv) := Fr.hom_ext fun g => by
      change z (Fr.of R g) = D.sat x (Fr.lift γ hv (Fr.of R g))
      rw [Fr.lift_of]
      exact propext (hx g).symm
    change z v
    have hz : z u := hz
    rw [hzx] at hz ⊢
    exact sat_mono h hz
  refine ⟨hv, fun u v h => le_antisymm (key u v h.le) (key v u h.ge), fun a => ?_⟩
  obtain ⟨𝒮, rfl⟩ := hgen a
  refine ⟨sSup ((fun T : Finset G => T.inf (Fr.of R)) '' 𝒮), ?_⟩
  rw [map_sSup, Set.image_image]
  congr 1
  refine Set.image_congr fun T _ => ?_
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun g _ => Fr.lift_of γ hv g

/-- In a coherent localic system, a lattice homomorphism `KΩD → 2` is a point. -/
theorem IsLocalic.exists_pt_of_hom [IsCoherentFrame D.Ω] (hD : D.IsLocalic)
    {φ : Compacts D.Ω → Prop}
    (top : φ ⊤) (bot : ¬ φ ⊥) (inf : ∀ a b, φ (a ⊓ b) ↔ φ a ∧ φ b)
    (sup : ∀ a b, φ (a ⊔ b) ↔ φ a ∨ φ b) : ∃ x : D.pt, ∀ k : Compacts D.Ω, D.sat x k.1 ↔ φ k := by
  let g : BoundedLatticeHom (Compacts D.Ω) Prop :=
    { toFun := φ
      map_sup' := fun a b => propext (sup a b)
      map_inf' := fun a b => propext (inf a b)
      map_top' := eq_true top
      map_bot' := eq_false bot }
  obtain ⟨x, hx⟩ := (isLocalic_iff_bijective.1 hD).2
    ((idealLift g).comp (frameHomOfOrderIso (IsCoherentFrame.algebraic (A := D.Ω)).idealIso))
  refine ⟨x, fun k => ?_⟩
  rw [hx]
  have : (IsCoherentFrame.algebraic (A := D.Ω)).idealIso k.1 = principal k :=
    Ideal.ext (Set.ext fun l => (IsAlgebraicDcpo.mem_toIdeal IsCoherentFrame.algebraic).trans
      (mem_principal (x := l) (y := k)).symm)
  exact iff_of_eq ((congrArg (idealLift g) this).trans (idealLift_principal g k))

/-- The same, phrased for models of the relations `SublatticeRel`. -/
theorem IsLocalic.exists_pt_of_validates [IsCoherentFrame D.Ω] (hD : D.IsLocalic)
    {ι : Compacts D.Ω → G} {φ : G → Prop} (h : Validates (SublatticeRel ι) φ) (top : φ (ι ⊤)) :
    ∃ x : D.pt, ∀ k : Compacts D.Ω, D.sat x k.1 ↔ φ (ι k) := by
  obtain ⟨hb, hi, hs⟩ := validates_sublatticeRel_iff.1 h
  exact hD.exists_pt_of_hom (φ := fun k => φ (ι k)) top (fun h => (iff_of_eq hb).1 h)
    (fun a b => iff_of_eq (hi a b)) fun a b => iff_of_eq (hs a b)

theorem sat_validates [IsCoherentFrame D.Ω] {ι : Compacts D.Ω → G} {φ : G → Prop} {x : D.pt}
    (h : ∀ k : Compacts D.Ω, φ (ι k) ↔ D.sat x k.1) : Validates (SublatticeRel ι) φ := by
  refine validates_sublatticeRel_iff.2 ⟨?_, fun a b => ?_, fun a b => ?_⟩
  · exact eq_false fun h' => not_sat_bot ((h ⊥).1 h')
  · exact propext ((h _).trans (sat_inf.trans (and_congr (h a).symm (h b).symm)))
  · refine propext ((h _).trans (Iff.trans ?_ (or_congr (h a).symm (h b).symm)))
    exact iff_of_eq (map_sup (D.sat x) a.1 b.1)

end TopSystem

end Presentation

end TopologyViaLogic
