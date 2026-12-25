module

public import Mathlib.Topology.Spectral.Basic
public import TopologyViaLogic.Chapter4.Presentation
public import TopologyViaLogic.Chapter5.Sober
public import TopologyViaLogic.Chapter8.CompactProduct
public import TopologyViaLogic.Chapter9.Algebraic

/-!
# Section 9.2: spectral locales

Coherent frames are characterized in three ways (Theorem 9.2.2). The class `IsCoherentFrame` uses
the third one, algebraicity together with closure of the compact elements under finite meets.
-/

@[expose] public section

open Order Order.Ideal TopologicalSpace

universe u v w v₁

namespace TopologyViaLogic

section Transport

variable {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B]

theorem _root_.IsCompactElement.orderIso {a : A} (h : IsCompactElement a) (e : A ≃o B) :
    IsCompactElement (e a) := by
  intro S u hne hd hu hle
  obtain ⟨x, ⟨s, hs, rfl⟩, hx⟩ := h (e.symm '' S) (e.symm u) (hne.image _)
    (hd.image_of_monotone e.symm.monotone) (e.symm.isLUB_image'.2 hu)
    (e.le_symm_apply.2 hle)
  exact ⟨s, hs, e.le_symm_apply.1 hx⟩

theorem isCompactElement_orderIso_iff (e : A ≃o B) {a : A} :
    IsCompactElement (e a) ↔ IsCompactElement a :=
  ⟨fun h => by simpa using h.orderIso e.symm, fun h => h.orderIso e⟩

/-- An order isomorphism of frames, as a frame homomorphism. -/
def frameHomOfOrderIso {A : Type u} {B : Type v} [Frame A] [Frame B] (e : A ≃o B) :
    FrameHom A B where
  toFun := e
  map_inf' := e.map_inf
  map_top' := e.map_top
  map_sSup' S := by rw [e.map_sSup, sSup_image]

@[simp] theorem frameHomOfOrderIso_apply {A : Type u} {B : Type v} [Frame A] [Frame B]
    (e : A ≃o B) (a : A) : frameHomOfOrderIso e a = e a := rfl

end Transport

section Coherent

/-- A coherent frame, in the form of Theorem 9.2.2 (iii): it is algebraic, and its compact elements
are closed under finite meets. -/
class IsCoherentFrame (A : Type u) [Frame A] : Prop where
  sSup_compactsBelow : ∀ a : A, sSup (compactsBelow a) = a
  top_compact : IsCompactElement (⊤ : A)
  inf_compact : ∀ a b : A, IsCompactElement a → IsCompactElement b → IsCompactElement (a ⊓ b)

variable {A : Type u} [Frame A] {B : Type v} [Frame B]

theorem isCoherentFrame_iff : IsCoherentFrame A ↔ IsAlgebraicDcpo A ∧
    ∀ S : Finset A, (∀ a ∈ S, IsCompactElement a) → IsCompactElement (S.inf id) := by
  classical
  rw [isAlgebraicDcpo_iff]
  constructor
  · rintro ⟨h, ht, hi⟩
    exact ⟨h, fun S hS => Finset.inf_induction (p := IsCompactElement) ht
      (fun a ha b hb => hi a b ha hb) hS⟩
  · rintro ⟨h, hS⟩
    exact ⟨h, by simpa using hS ∅, fun a b ha hb => by simpa using hS {a, b} (by simp [ha, hb])⟩

theorem IsCoherentFrame.algebraic [IsCoherentFrame A] : IsAlgebraicDcpo A :=
  isAlgebraicDcpo_iff.2 IsCoherentFrame.sSup_compactsBelow

/-- Two opens can be separated by a compact one. -/
theorem IsCoherentFrame.le_iff [IsCoherentFrame A] {a b : A} :
    a ≤ b ↔ ∀ k, IsCompactElement k → k ≤ a → k ≤ b := IsCoherentFrame.algebraic.le_iff

theorem IsCoherentFrame.of_orderIso [IsCoherentFrame A] (e : A ≃o B) : IsCoherentFrame B where
  sSup_compactsBelow b := by
    refine le_antisymm (sSup_le fun k hk => hk.2) ?_
    rw [← e.symm.le_iff_le, IsCoherentFrame.le_iff]
    exact fun k hk hkb => e.le_symm_apply.2 (le_sSup ⟨hk.orderIso e, e.le_symm_apply.1 hkb⟩)
  top_compact := by simpa using (IsCoherentFrame.top_compact (A := A)).orderIso e
  inf_compact a b ha hb := by
    have := (IsCoherentFrame.inf_compact _ _ (ha.orderIso e.symm) (hb.orderIso e.symm)).orderIso e
    simpa using this

section Compacts

variable [IsCoherentFrame A]

instance : DistribLattice (Compacts A) where
  __ := Subtype.lattice (P := IsCompactElement (α := A)) (fun _ _ h h' => h.sup h')
    (fun _ _ h h' => IsCoherentFrame.inf_compact _ _ h h')
  le_sup_inf a b c := le_sup_inf (x := a.1) (y := b.1) (z := c.1)

instance : BoundedOrder (Compacts A) where
  top := ⟨⊤, IsCoherentFrame.top_compact⟩
  le_top a := le_top (a := a.1)
  bot := ⟨⊥, .bot⟩
  bot_le a := bot_le (a := a.1)

/-- The inclusion of the lattice `KA` in `A`. -/
def compactsHom (A : Type u) [Frame A] [IsCoherentFrame A] : BoundedLatticeHom (Compacts A) A where
  toFun := Subtype.val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem compactsHom_apply (k : Compacts A) : compactsHom A k = k.1 := rfl

theorem Compacts.val_finsetSup {ι : Type*} (T : Finset ι) (f : ι → Compacts A) :
    (T.sup f).1 = T.sup fun i => (f i).1 := map_finset_sup (compactsHom A) T f

theorem Compacts.val_finsetInf {ι : Type*} (T : Finset ι) (f : ι → Compacts A) :
    (T.inf f).1 = T.inf fun i => (f i).1 := map_finset_inf (compactsHom A) T f

end Compacts

/-- Theorem 9.2.2, (ii) implies (iii). -/
instance (K : Type u) [DistribLattice K] [BoundedOrder K] : IsCoherentFrame (Ideal K) where
  sSup_compactsBelow := isAlgebraicDcpo_iff.1 (isAlgebraicDcpo_ideal K)
  top_compact := principal_top (P := K) ▸ isCompactElement_principal ⊤
  inf_compact I J hI hJ := by
    obtain ⟨x, rfl⟩ := isCompactElement_ideal_iff.1 hI
    obtain ⟨y, rfl⟩ := isCompactElement_ideal_iff.1 hJ
    exact isCompactElement_ideal_iff.2 ⟨x ⊓ y, map_inf (principalHom K) x y⟩

/-- The compact elements of `Idl(K)` form a copy of `K`. -/
noncomputable def compactsIdealIso (K : Type u) [DistribLattice K] [BoundedOrder K] :
    K ≃o Compacts (Ideal K) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x => (⟨principal x, isCompactElement_principal x⟩ : Compacts (Ideal K)))
    fun _ _ => principal_le_principal_iff) fun ⟨_, hI⟩ => by
      obtain ⟨x, rfl⟩ := isCompactElement_ideal_iff.1 hI
      exact ⟨x, rfl⟩

end Coherent

section Presentation

/-- Elements of the free frame that are built from the generators by finite meets and joins. -/
inductive Finitary {G : Type u} : FreeFrame G → Prop
  | of (g : G) : Finitary (.of g)
  | top : Finitary ⊤
  | bot : Finitary ⊥
  | inf {a b : FreeFrame G} : Finitary a → Finitary b → Finitary (a ⊓ b)
  | sup {a b : FreeFrame G} : Finitary a → Finitary b → Finitary (a ⊔ b)

/-- Definition 9.2.1. A presentation is coherent if there are no infinite joins in its
relations. -/
def IsCoherentRel {G : Type u} (R : FreeFrame G → FreeFrame G → Prop) : Prop :=
  ∀ a b, R a b → Finitary a ∧ Finitary b

variable {G : Type u} {R : FreeFrame G → FreeFrame G → Prop}

/-- The sublattice of `Fr⟨G | R⟩` generated by the generators; it plays the role of the
distributive lattice presented by `⟨G | R⟩`. -/
abbrev FinitaryPart (R : FreeFrame G → FreeFrame G → Prop) : Type u :=
  {x : Fr R // ∃ a, Finitary a ∧ Fr.mk R a = x}

instance : DistribLattice (FinitaryPart R) where
  __ := Subtype.lattice (P := fun x : Fr R => ∃ a, Finitary a ∧ Fr.mk R a = x)
    (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a ⊔ b, ha.sup hb, map_sup _ _ _⟩)
    (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a ⊓ b, ha.inf hb, map_inf _ _ _⟩)
  le_sup_inf a b c := le_sup_inf (x := a.1) (y := b.1) (z := c.1)

instance : BoundedOrder (FinitaryPart R) where
  top := ⟨⊤, ⊤, .top, map_top _⟩
  le_top a := le_top (a := a.1)
  bot := ⟨⊥, ⊥, .bot, map_bot _⟩
  bot_le a := bot_le (a := a.1)

/-- The inclusion of the lattice presented by `⟨G | R⟩` in the frame presented by it. -/
def finitaryHom (R : FreeFrame G → FreeFrame G → Prop) :
    BoundedLatticeHom (FinitaryPart R) (Fr R) where
  toFun := Subtype.val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- A finitary element, as an element of the lattice presented by `⟨G | R⟩`. -/
def Finitary.part {a : FreeFrame G} (ha : Finitary a) (R : FreeFrame G → FreeFrame G → Prop) :
    FinitaryPart R := ⟨Fr.mk R a, a, ha, rfl⟩

theorem Finitary.lift_principal {a : FreeFrame G} (ha : Finitary a) :
    FreeFrame.lift (fun g => principal ((Finitary.of g).part R)) a = principal (ha.part R) := by
  induction ha with
  | of g => exact FreeFrame.lift_of _ _
  | top => rw [map_top, ← principal_top]; exact congrArg principal (Subtype.ext (map_top _).symm)
  | bot => rw [map_bot, ← principal_bot]; exact congrArg principal (Subtype.ext (map_bot _).symm)
  | inf ha hb iha ihb =>
    rw [map_inf, iha, ihb]
    refine (map_inf (principalHom _) _ _).symm.trans ?_
    exact congrArg principal (Subtype.ext (map_inf _ _ _).symm)
  | sup ha hb iha ihb =>
    rw [map_sup, iha, ihb]
    refine (map_sup (principalHom _) _ _).symm.trans ?_
    exact congrArg principal (Subtype.ext (map_sup _ _ _).symm)

/-- The homomorphism from the presented frame to the ideal completion. -/
def IsCoherentRel.toIdeal (hR : IsCoherentRel R) : FrameHom (Fr R) (Ideal (FinitaryPart R)) :=
  Fr.lift (fun g => principal ((Finitary.of g).part R)) fun a b hab => by
    obtain ⟨ha, hb⟩ := hR a b hab
    have h : ha.part R ≤ hb.part R := by
      have := Fr.validates_of a b hab
      rwa [Fr.lift_of_eq_mk] at this
    exact ha.lift_principal.le.trans ((principal_mono h).trans hb.lift_principal.ge)

theorem IsCoherentRel.toIdeal_mk (hR : IsCoherentRel R) {a : FreeFrame G} (ha : Finitary a) :
    hR.toIdeal (Fr.mk R a) = principal (ha.part R) :=
  (Fr.lift_mk _ _ a).trans ha.lift_principal

/-- Theorem 9.2.2, (i) implies (ii): a frame with a coherent presentation is the ideal completion
of the distributive lattice with the same presentation. -/
def IsCoherentRel.iso (hR : IsCoherentRel R) : Fr R ≃o Ideal (FinitaryPart R) where
  toFun := hR.toIdeal
  invFun := idealLift (finitaryHom R)
  left_inv x := by
    have : (idealLift (finitaryHom R)).comp hR.toIdeal = FrameHom.id _ := by
      ext g
      change idealLift (finitaryHom R) (hR.toIdeal (Fr.mk R (.of g))) = Fr.of R g
      rw [hR.toIdeal_mk (.of g), idealLift_principal]
      rfl
    exact DFunLike.congr_fun this x
  right_inv I := by
    have : hR.toIdeal.comp (idealLift (finitaryHom R)) = FrameHom.id _ := by
      refine idealHom_ext ?_
      rintro ⟨_, a, ha, rfl⟩
      change hR.toIdeal (idealLift (finitaryHom R) (principal (ha.part R))) = _
      rw [idealLift_principal]
      exact hR.toIdeal_mk ha
    exact DFunLike.congr_fun this I
  map_rel_iff' {x y} := by
    have key (x : Fr R) : idealLift (finitaryHom R) (hR.toIdeal x) = x := by
      have : (idealLift (finitaryHom R)).comp hR.toIdeal = FrameHom.id _ := by
        ext g
        change idealLift (finitaryHom R) (hR.toIdeal (Fr.mk R (.of g))) = Fr.of R g
        rw [hR.toIdeal_mk (.of g), idealLift_principal]
        rfl
      exact DFunLike.congr_fun this x
    refine ⟨fun h => ?_, fun h => OrderHomClass.mono hR.toIdeal h⟩
    rw [← key x, ← key y]
    exact OrderHomClass.mono (idealLift (finitaryHom R)) h

theorem IsCoherentRel.isCoherentFrame (hR : IsCoherentRel R) : IsCoherentFrame (Fr R) :=
  .of_orderIso hR.iso.symm

/-- The compact elements of a coherently presented frame are the finite joins of finite meets of
generators. -/
theorem IsCoherentRel.isCompactElement_iff (hR : IsCoherentRel R) {x : Fr R} :
    IsCompactElement x ↔ ∃ a, Finitary a ∧ Fr.mk R a = x := by
  rw [← isCompactElement_orderIso_iff hR.iso, isCompactElement_ideal_iff]
  constructor
  · rintro ⟨⟨y, a, ha, rfl⟩, h⟩
    exact ⟨a, ha, hR.iso.injective ((hR.toIdeal_mk ha).trans h)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha.part R, (hR.toIdeal_mk ha).symm⟩

/-- The relations that hold in a distributive lattice `K`, as a presentation on the generating
set `K`. -/
inductive LatticeRel (K : Type u) [DistribLattice K] [BoundedOrder K] :
    FreeFrame K → FreeFrame K → Prop
  | top : LatticeRel K ⊤ (.of ⊤)
  | bot : LatticeRel K (.of ⊥) ⊥
  | mono (x y : K) (h : x ≤ y) : LatticeRel K (.of x) (.of y)
  | inf (x y : K) : LatticeRel K (.of x ⊓ .of y) (.of (x ⊓ y))
  | sup (x y : K) : LatticeRel K (.of (x ⊔ y)) (.of x ⊔ .of y)

section LatticeRel

variable {K : Type u} [DistribLattice K] [BoundedOrder K]

theorem isCoherentRel_latticeRel : IsCoherentRel (LatticeRel K) := by
  rintro _ _ (_ | _ | _ | _ | _)
  exacts [⟨.top, .of _⟩, ⟨.of _, .bot⟩, ⟨.of _, .of _⟩, ⟨.inf (.of _) (.of _), .of _⟩,
    ⟨.of _, .sup (.of _) (.of _)⟩]

theorem validates_latticeRel {A : Type v} [Frame A] (f : BoundedLatticeHom K A) :
    Validates (LatticeRel K) f := by
  rintro _ _ (_ | _ | ⟨_, _, h⟩ | _ | _)
  · simp
  · simp
  · simpa using OrderHomClass.mono f h
  · simp
  · simp

/-- `K` in the frame presented by its lattice relations. -/
def latticeRelHom (K : Type u) [DistribLattice K] [BoundedOrder K] :
    BoundedLatticeHom K (Fr (LatticeRel K)) :=
  have h := Fr.validates_of (R := LatticeRel K)
  have mono {x y : K} (hxy : x ≤ y) : Fr.of (LatticeRel K) x ≤ Fr.of (LatticeRel K) y := by
    simpa using h _ _ (.mono x y hxy)
  { toFun := Fr.of _
    map_sup' x y := le_antisymm (by simpa using h _ _ (.sup x y))
      (sup_le (mono le_sup_left) (mono le_sup_right))
    map_inf' x y := le_antisymm (le_inf (mono inf_le_left) (mono inf_le_right))
      (by simpa using h _ _ (.inf x y))
    map_top' := top_le_iff.1 (by simpa using h _ _ .top)
    map_bot' := le_bot_iff.1 (by simpa using h _ _ .bot) }

/-- Theorem 9.2.2, (ii) implies (i): `Idl(K)` is presented coherently by the lattice relations
of `K`. -/
theorem isPresentedBy_ideal : IsPresentedBy (LatticeRel K) (principal : K → Ideal K) := by
  refine ⟨validates_latticeRel (principalHom K), ?_⟩
  set f := Fr.lift (principal : K → Ideal K) (validates_latticeRel (principalHom K))
  have hf (x : K) : f (Fr.of (LatticeRel K) x) = principal x :=
    Fr.lift_of principal (validates_latticeRel (principalHom K)) x
  have h1 : (idealLift (latticeRelHom K)).comp f = FrameHom.id _ := by
    ext x
    change idealLift (latticeRelHom K) (f (Fr.of (LatticeRel K) x)) = Fr.of (LatticeRel K) x
    rw [hf, idealLift_principal]
    rfl
  have h2 : f.comp (idealLift (latticeRelHom K)) = FrameHom.id _ := by
    refine idealHom_ext fun x => ?_
    change f (idealLift (latticeRelHom K) (principal x)) = principal x
    rw [idealLift_principal]
    exact hf x
  exact Function.bijective_iff_has_inverse.2
    ⟨idealLift (latticeRelHom K), DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩

end LatticeRel

/-- An order isomorphism from a bijective frame homomorphism. -/
noncomputable def orderIsoOfBijective {A : Type u} {B : Type v} [Frame A] [Frame B]
    (f : FrameHom A B) (hf : Function.Bijective f) : A ≃o B :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f fun a b => by
    rw [← inf_eq_left, ← map_inf, hf.1.eq_iff, inf_eq_left]) hf.2

@[simp] theorem orderIsoOfBijective_apply {A : Type u} {B : Type v} [Frame A] [Frame B]
    (f : FrameHom A B) (hf : Function.Bijective f) (a : A) : orderIsoOfBijective f hf a = f a := rfl

/-- Theorem 9.2.2. -/
theorem isCoherentFrame_tfae (A : Type u) [Frame A] : List.TFAE
    [∃ (G : Type u) (R : FreeFrame G → FreeFrame G → Prop) (γ : G → A),
        IsCoherentRel R ∧ IsPresentedBy R γ,
     ∃ (K : Type u) (_ : DistribLattice K) (_ : BoundedOrder K), Nonempty (A ≃o Ideal K),
     IsCoherentFrame A] := by
  tfae_have 1 → 2 := by
    rintro ⟨G, R, γ, hR, h, hb⟩
    exact ⟨FinitaryPart R, inferInstance, inferInstance,
      ⟨(orderIsoOfBijective _ hb).symm.trans hR.iso⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨K, _, _, ⟨e⟩⟩
    exact .of_orderIso e.symm
  tfae_have 3 → 1 := by
    intro _
    let e : A ≃o Ideal (Compacts A) := IsCoherentFrame.algebraic.idealIso
    obtain ⟨h, hb⟩ := isPresentedBy_ideal (K := Compacts A)
    have hv : Validates (LatticeRel (Compacts A)) (Subtype.val : Compacts A → A) :=
      validates_latticeRel (compactsHom A)
    refine ⟨Compacts A, LatticeRel _, Subtype.val, isCoherentRel_latticeRel, hv, ?_⟩
    have key : (Fr.lift (Subtype.val : Compacts A → A) hv : Fr (LatticeRel (Compacts A)) → A) =
        e.symm ∘ Fr.lift _ h := by
      have : Fr.lift (Subtype.val : Compacts A → A) hv =
          (frameHomOfOrderIso e.symm).comp (Fr.lift _ h) := by
        ext x
        rw [Fr.lift_of]
        change _ = e.symm (Fr.lift _ h (Fr.of _ x))
        rw [Fr.lift_of, OrderIso.eq_symm_apply]
        exact Ideal.ext (Set.ext fun k =>
          (IsAlgebraicDcpo.mem_toIdeal IsCoherentFrame.algebraic).trans
            (mem_principal (x := k) (y := x)).symm)
      exact congrArg DFunLike.coe this
    rw [key]
    exact e.symm.bijective.comp hb
  tfae_finish

end Presentation

namespace TopSystem

/-- Definition 9.2.3: a system is spectral if it is (homeomorphic to) a locale with a coherent
frame. -/
structure IsSpectral (D : TopSystem.{u, v}) : Prop where
  localic : D.IsLocalic
  coherent : IsCoherentFrame D.Ω

/-- Definition 9.2.3: the spectrum of a distributive lattice. -/
def spectrum (K : Type u) [DistribLattice K] [BoundedOrder K] : TopSystem.{u, u} :=
  ofFrame (Ideal K)

theorem isSpectral_spectrum (K : Type u) [DistribLattice K] [BoundedOrder K] :
    (spectrum K).IsSpectral :=
  ⟨isLocalic_ofFrame _, inferInstanceAs (IsCoherentFrame (Ideal K))⟩

/-- The points of `Spec K` are the lattice homomorphisms from `K` to `2`. -/
def spectrumPointEquiv (K : Type u) [DistribLattice K] [BoundedOrder K] :
    BoundedLatticeHom K Prop ≃ (spectrum K).pt := idealHomEquiv K Prop

variable {D : TopSystem.{u, v}}

/-- The frame part of a homeomorphism is an order isomorphism. -/
def Homeo.orderIso {E : TopSystem.{w, v₁}} (h : Homeo D E) : E.Ω ≃o D.Ω where
  toFun := h.hom.Ω
  invFun := h.inv.Ω
  left_inv := h.inv_Ω_hom_Ω
  right_inv := h.hom_Ω_inv_Ω
  map_rel_iff' {a b} := ⟨fun hab => by
    simpa using (OrderHomClass.mono h.inv.Ω hab : h.inv.Ω (h.hom.Ω a) ≤ h.inv.Ω (h.hom.Ω b)),
    fun hab => OrderHomClass.mono h.hom.Ω hab⟩

/-- Isomorphic frames give homeomorphic locales. -/
def homeoOfOrderIso {A : Type u} {B : Type v} [Frame A] [Frame B] (e : A ≃o B) :
    Homeo (ofFrame A) (ofFrame B) where
  hom := (homLocaleEquiv A B).symm (frameHomOfOrderIso e.symm)
  inv := (homLocaleEquiv B A).symm (frameHomOfOrderIso e)
  hom_inv := hom_ofFrame_ext (by ext a; exact e.symm_apply_apply a)
  inv_hom := hom_ofFrame_ext (by ext a; exact e.apply_symm_apply a)

/-- A localic system is homeomorphic to the locale of its frame. -/
noncomputable def IsLocalic.homeoLoc (hD : D.IsLocalic) : Homeo D (ofFrame D.Ω) :=
  .ofBijective (D.locMap) (isLocalic_iff_bijective.1 hD) Function.bijective_id

/-- Definition 9.2.3: `D` is spectral iff it is homeomorphic to `Spec KΩD`. -/
noncomputable def IsSpectral.homeoSpectrum (hD : D.IsSpectral) :
    haveI := hD.coherent
    Homeo D (spectrum (Compacts D.Ω)) :=
  haveI := hD.coherent
  hD.localic.homeoLoc.trans (homeoOfOrderIso IsCoherentFrame.algebraic.idealIso)

theorem IsSpectral.of_homeo {E : TopSystem.{w, v}} (hE : E.IsSpectral) (h : Homeo D E) :
    D.IsSpectral := by
  obtain ⟨⟨A, _, ⟨e⟩⟩, hc⟩ := hE
  exact ⟨⟨A, _, ⟨h.trans e⟩⟩, .of_orderIso h.orderIso⟩

theorem isSpectral_iff_exists : D.IsSpectral ↔
    ∃ (K : Type v) (_ : DistribLattice K) (_ : BoundedOrder K), Nonempty (Homeo D (spectrum K)) :=
  ⟨fun h => haveI := h.coherent; ⟨Compacts D.Ω, inferInstance, inferInstance, ⟨h.homeoSpectrum⟩⟩,
    fun ⟨K, _, _, ⟨h⟩⟩ => (isSpectral_spectrum K).of_homeo h⟩

theorem isScottOpenFilter_Ici_iff {A : Type v} [Frame A] {a : A} :
    IsScottOpenFilter (Set.Ici a) ↔ IsCompactElement a := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  exact ⟨fun h => h.exists_mem_of_directed, fun h =>
    ⟨.of_inf (.Ici a) le_top fun _ h _ h' => le_inf h h', h⟩⟩

theorem IsSpatial.conj_extent (hD : D.IsSpatial) (a : D.Ω) :
    D.conj (D.extent a) = Set.Ici a :=
  Set.ext fun _ => ⟨fun h => hD.le_of_forall_sat h, fun h _ hx => sat_mono h hx⟩

/-- In a spatial system, an open is a compact element of the frame iff its extent is a compact
set of points. -/
theorem IsSpatial.isCompactSet_extent_iff (hD : D.IsSpatial) {a : D.Ω} :
    D.IsCompactSet (D.extent a) ↔ IsCompactElement a := by
  rw [IsCompactSet, hD.conj_extent, isScottOpenFilter_Ici_iff]

/-- Theorem 9.2.4: spectral locales are spatial. -/
theorem IsSpectral.isSpatial (hD : D.IsSpectral) : D.IsSpatial := by
  have := hD.coherent
  refine ((isSpatial_tfae D).out 1 3).2 fun a b hab => IsCoherentFrame.le_iff.2 fun e he hea => ?_
  by_contra heb
  obtain ⟨p, hp, hbp, hep⟩ := (isScottOpenFilter_Ici_iff.2 he).exists_prime (a := b) heb
  obtain ⟨x, hx⟩ := (isLocalic_iff_bijective.1 hD.localic).2 (pointOfPrime p hp)
  have hsat (c : D.Ω) : D.sat x c ↔ ¬ c ≤ p := by rw [hx]; exact pointOfPrime_apply hp c
  exact (hsat b).1 (hab x (sat_mono hea ((hsat e).2 hep))) hbp

/-- A point satisfying `a` satisfies some compact open below `a`. -/
theorem sat_iff_exists_compact [IsCoherentFrame D.Ω] {x : D.pt} {a : D.Ω} :
    D.sat x a ↔ ∃ k, IsCompactElement k ∧ k ≤ a ∧ D.sat x k := by
  constructor
  · intro h
    rw [← IsCoherentFrame.sSup_compactsBelow a, sat_sSup] at h
    obtain ⟨k, hk, hx⟩ := h
    exact ⟨k, hk.1, hk.2, hx⟩
  · exact fun ⟨k, _, hk, hx⟩ => sat_mono hk hx

/-- Theorem 9.2.4: spectral locales are locally compact. -/
theorem IsSpectral.isLocallyCompact (hD : D.IsSpectral) : D.IsLocallyCompact := by
  have := hD.coherent
  intro x a hx
  obtain ⟨k, hk, hka, hxk⟩ := sat_iff_exists_compact.1 hx
  exact ⟨D.extent k, k, hD.isSpatial.isCompactSet_extent_iff.2 hk, hxk, subset_rfl,
    fun y hy => sat_mono hka hy⟩

section Space

variable {X : Type u} [TopologicalSpace X]

theorem isCoherentFrame_opens_iff : IsCoherentFrame (Opens X) ↔
    (∀ S : Finset (Opens X), (∀ U ∈ S, IsCompact (U : Set X)) →
      IsCompact ((S.inf id : Opens X) : Set X)) ∧
    Opens.IsBasis {U : Opens X | IsCompact (U : Set X)} := by
  rw [isCoherentFrame_iff, isAlgebraicDcpo_iff, and_comm]
  simp only [Opens.isCompactElement_iff]
  refine and_congr Iff.rfl ?_
  rw [Opens.isBasis_iff_cover]
  constructor
  · exact fun h U => ⟨compactsBelow U, fun V hV => (Opens.isCompactElement_iff V).1 hV.1,
      (h U).symm⟩
  · intro h U
    refine le_antisymm (sSup_le fun _ hk => hk.2) ?_
    obtain ⟨S, hS, hU⟩ := h U
    conv_lhs => rw [hU]
    exact sSup_le_sSup fun V hV =>
      ⟨(Opens.isCompactElement_iff V).2 (hS hV), hU ▸ le_sSup hV⟩

/-- Proposition 9.2.5. -/
theorem isSpectral_ofSpace_iff : (ofSpace X).IsSpectral ↔ IsSober X ∧
    (∀ S : Finset (Opens X), (∀ U ∈ S, IsCompact (U : Set X)) →
      IsCompact ((S.inf id : Opens X) : Set X)) ∧
    Opens.IsBasis {U : Opens X | IsCompact (U : Set X)} := by
  rw [← isLocalic_ofSpace_iff, ← isCoherentFrame_opens_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The book's spectral spaces are Mathlib's `SpectralSpace`s. -/
theorem isSpectral_ofSpace_iff_spectralSpace : (ofSpace X).IsSpectral ↔ SpectralSpace X := by
  classical
  rw [isSpectral_ofSpace_iff, isSober_iff]
  constructor
  · rintro ⟨⟨_, _⟩, hS, hb⟩
    have : CompactSpace X := ⟨by simpa using hS ∅⟩
    have : QuasiSeparatedSpace X := ⟨fun U V hU hU' hV hV' => by
      simpa using hS {⟨U, hU⟩, ⟨V, hV⟩} (by simp [hU', hV'])⟩
    have : PrespectralSpace X := ⟨by
      refine (congrArg IsTopologicalBasis ?_).mpr hb
      ext U
      exact ⟨fun ⟨h, h'⟩ => ⟨⟨U, h⟩, h', rfl⟩, fun ⟨V, hV, h⟩ => h ▸ ⟨V.isOpen, hV⟩⟩⟩
    constructor
  · intro _
    refine ⟨⟨inferInstance, inferInstance⟩, fun S hS => ?_, ?_⟩
    · exact Finset.inf_induction (p := fun U : Opens X => IsCompact (U : Set X))
        (by simpa using isCompact_univ)
        (fun U hU V hV => QuasiSeparatedSpace.inter_isCompact _ _ U.isOpen hU V.isOpen hV) hS
    · refine (congrArg IsTopologicalBasis ?_).mpr (PrespectralSpace.isTopologicalBasis (X := X))
      ext U
      exact ⟨fun ⟨V, hV, h⟩ => h ▸ ⟨V.isOpen, hV⟩, fun ⟨h, h'⟩ => ⟨⟨U, h⟩, h', rfl⟩⟩

end Space

end TopSystem

end TopologyViaLogic
