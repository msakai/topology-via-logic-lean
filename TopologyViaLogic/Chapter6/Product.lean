module

public import Mathlib.Topology.Constructions.SumProd
public import TopologyViaLogic.Chapter4.Presentation
public import TopologyViaLogic.Chapter5.Sober
public import TopologyViaLogic.Chapter6.Subsystem

/-!
# Section 6.4: tensor products of frames and topological products

`Tensor A B` is presented exactly as in Definition 6.4.1, with finite meets split into the empty
and the binary case. Infinite products are in `TopologyViaLogic.Chapter6.GeneralProduct`.
-/

@[expose] public section

open Order TopologicalSpace

universe u v w u₁ v₁ u₂ v₂

namespace TopologyViaLogic

section Tensor

variable {A : Type u} [Frame A] {B : Type v} [Frame B] {C : Type w} [Frame C]

variable (A B) in
/-- The equations of Definition 6.4.1; the generator `(a, b)` is the book's `a ⊗ b`. -/
inductive TensorRel : FreeFrame (A × B) → FreeFrame (A × B) → Prop
  | top : TensorRel ⊤ (.of (⊤, ⊤))
  | inf (p q : A × B) : TensorRel (.of p ⊓ .of q) (.of (p ⊓ q))
  | sSup_left (S : Set A) (b : B) : TensorRel (⨆ a ∈ S, .of (a, b)) (.of (sSup S, b))
  | sSup_right (a : A) (S : Set B) : TensorRel (⨆ b ∈ S, .of (a, b)) (.of (a, sSup S))

theorem validates_tensorRel_iff {φ : A × B → C} :
    Validates (SymmRel (TensorRel A B)) φ ↔
      φ (⊤, ⊤) = ⊤ ∧ (∀ p q, φ (p ⊓ q) = φ p ⊓ φ q) ∧
      (∀ S b, φ (sSup S, b) = ⨆ a ∈ S, φ (a, b)) ∧ ∀ a S, φ (a, sSup S) = ⨆ b ∈ S, φ (a, b) := by
  rw [validates_symmRel_iff]
  constructor
  · intro h
    refine ⟨?_, fun p q => ?_, fun S b => ?_, fun a S => ?_⟩
    · simpa using (h _ _ .top).symm
    · simpa using (h _ _ (.inf p q)).symm
    · simpa [map_iSup] using (h _ _ (.sSup_left S b)).symm
    · simpa [map_iSup] using (h _ _ (.sSup_right a S)).symm
  · rintro ⟨h1, h2, h3, h4⟩ _ _ (_ | ⟨p, q⟩ | ⟨S, b⟩ | ⟨a, S⟩)
    · simp [h1]
    · simp only [map_inf, FreeFrame.lift_of, h2]
    · simp [map_iSup, h3]
    · simp [map_iSup, h4]

variable (A B) in
/-- Definition 6.4.1. The tensor product of two frames. -/
def Tensor : Type (max u v) := Fr (SymmRel (TensorRel A B))

instance : Frame (Tensor A B) := inferInstanceAs (Frame (Fr _))

/-- The generator `a ⊗ b`. -/
def tmul (a : A) (b : B) : Tensor A B := Fr.of (SymmRel (TensorRel A B)) (a, b)

theorem tmul_top_top : tmul (⊤ : A) (⊤ : B) = ⊤ :=
  (validates_tensorRel_iff.1 (Fr.validates_of (R := SymmRel (TensorRel A B)))).1

theorem tmul_inf_tmul (a a' : A) (b b' : B) :
    tmul a b ⊓ tmul a' b' = tmul (a ⊓ a') (b ⊓ b') :=
  ((validates_tensorRel_iff.1
    (Fr.validates_of (R := SymmRel (TensorRel A B)))).2.1 (a, b) (a', b')).symm

theorem sSup_tmul (S : Set A) (b : B) : tmul (sSup S) b = ⨆ a ∈ S, tmul a b :=
  (validates_tensorRel_iff.1 (Fr.validates_of (R := SymmRel (TensorRel A B)))).2.2.1 S b

theorem tmul_sSup (a : A) (S : Set B) : tmul a (sSup S) = ⨆ b ∈ S, tmul a b :=
  (validates_tensorRel_iff.1 (Fr.validates_of (R := SymmRel (TensorRel A B)))).2.2.2 a S

theorem tmul_mono {a a' : A} {b b' : B} (ha : a ≤ a') (hb : b ≤ b') : tmul a b ≤ tmul a' b' := by
  rw [← inf_eq_left, tmul_inf_tmul, inf_eq_left.2 ha, inf_eq_left.2 hb]

@[simp] theorem bot_tmul (b : B) : tmul (⊥ : A) b = ⊥ := by
  simpa using sSup_tmul (∅ : Set A) b

@[simp] theorem tmul_bot (a : A) : tmul a (⊥ : B) = ⊥ := by
  simpa using tmul_sSup a (∅ : Set B)

theorem sup_tmul (a a' : A) (b : B) : tmul (a ⊔ a') b = tmul a b ⊔ tmul a' b := by
  rw [← sSup_pair, sSup_tmul, iSup_pair]

theorem tmul_sup (a : A) (b b' : B) : tmul a (b ⊔ b') = tmul a b ⊔ tmul a b' := by
  rw [← sSup_pair, tmul_sSup, iSup_pair]

variable (A B) in
/-- Definition 6.4.1. The injection `a ↦ a ⊗ true`. -/
def tensorInl : FrameHom A (Tensor A B) where
  toFun a := tmul a ⊤
  map_top' := tmul_top_top
  map_inf' a a' := by rw [tmul_inf_tmul, inf_top_eq]
  map_sSup' S := by rw [sSup_tmul, sSup_image]

variable (A B) in
/-- Definition 6.4.1. The injection `b ↦ true ⊗ b`. -/
def tensorInr : FrameHom B (Tensor A B) where
  toFun b := tmul ⊤ b
  map_top' := tmul_top_top
  map_inf' b b' := by rw [tmul_inf_tmul, inf_top_eq]
  map_sSup' S := by rw [tmul_sSup, sSup_image]

theorem tensorInl_apply (a : A) : tensorInl A B a = tmul a ⊤ := rfl

theorem tensorInr_apply (b : B) : tensorInr A B b = tmul ⊤ b := rfl

theorem tmul_eq_inf (a : A) (b : B) : tmul a b = tensorInl A B a ⊓ tensorInr A B b := by
  rw [tensorInl_apply, tensorInr_apply, tmul_inf_tmul, inf_top_eq, top_inf_eq]

/-- The homomorphism out of a tensor product given by its two restrictions. -/
def tensorLift (f : FrameHom A C) (g : FrameHom B C) : FrameHom (Tensor A B) C :=
  Fr.lift (fun p => f p.1 ⊓ g p.2) <| validates_tensorRel_iff.2
    ⟨by simp, fun p q => by
        rw [Prod.fst_inf, Prod.snd_inf, map_inf, map_inf, inf_inf_inf_comm],
      fun S b => by simp only [map_sSup, sSup_image, iSup_inf_eq],
      fun a S => by simp only [map_sSup, sSup_image, inf_iSup_eq]⟩

@[simp] theorem tensorLift_tmul (f : FrameHom A C) (g : FrameHom B C) (a : A) (b : B) :
    tensorLift f g (tmul a b) = f a ⊓ g b := Fr.lift_of _ _ _

@[simp] theorem tensorLift_comp_inl (f : FrameHom A C) (g : FrameHom B C) :
    (tensorLift f g).comp (tensorInl A B) = f :=
  FrameHom.ext fun a => (tensorLift_tmul f g a ⊤).trans (by simp)

@[simp] theorem tensorLift_comp_inr (f : FrameHom A C) (g : FrameHom B C) :
    (tensorLift f g).comp (tensorInr A B) = g :=
  FrameHom.ext fun b => (tensorLift_tmul f g ⊤ b).trans (by simp)

theorem tensor_hom_ext {h k : FrameHom (Tensor A B) C}
    (hl : h.comp (tensorInl A B) = k.comp (tensorInl A B))
    (hr : h.comp (tensorInr A B) = k.comp (tensorInr A B)) : h = k := by
  refine Fr.hom_ext fun p => ?_
  change h (tmul p.1 p.2) = k (tmul p.1 p.2)
  rw [tmul_eq_inf, map_inf, map_inf]
  exact congrArg₂ _ (DFunLike.congr_fun hl p.1) (DFunLike.congr_fun hr p.2)

/-- Proposition 6.4.2. The tensor product is the coproduct of frames. -/
theorem existsUnique_tensorLift (f : FrameHom A C) (g : FrameHom B C) :
    ∃! h : FrameHom (Tensor A B) C,
      h.comp (tensorInl A B) = f ∧ h.comp (tensorInr A B) = g :=
  ⟨tensorLift f g, ⟨tensorLift_comp_inl f g, tensorLift_comp_inr f g⟩, fun _ hk =>
    tensor_hom_ext (hk.1.trans (tensorLift_comp_inl f g).symm)
      (hk.2.trans (tensorLift_comp_inr f g).symm)⟩

variable (A B C) in
/-- Proposition 6.4.2 as a bijection. For `C = Prop` this is the remark that the points of the
locale of `A ⊗ B` are pairs of points. -/
def tensorHomEquiv : FrameHom (Tensor A B) C ≃ FrameHom A C × FrameHom B C where
  toFun h := (h.comp (tensorInl A B), h.comp (tensorInr A B))
  invFun p := tensorLift p.1 p.2
  left_inv _ := tensor_hom_ext (tensorLift_comp_inl _ _) (tensorLift_comp_inr _ _)
  right_inv _ := Prod.ext (tensorLift_comp_inl _ _) (tensorLift_comp_inr _ _)

/-- The conditions of Lemma 6.4.3. -/
@[ext] structure TensorIdeal (A : Type u) (B : Type v) [Frame A] [Frame B] where
  /-- The underlying set of pairs. -/
  carrier : Set (A × B)
  lower : ∀ {a a' b b'}, a' ≤ a → b' ≤ b → (a, b) ∈ carrier → (a', b') ∈ carrier
  sSup_left : ∀ (X : Set A) (b : B), (∀ x ∈ X, (x, b) ∈ carrier) → (sSup X, b) ∈ carrier
  sSup_right : ∀ (a : A) (Y : Set B), (∀ y ∈ Y, (a, y) ∈ carrier) → (a, sSup Y) ∈ carrier

/-- The covers in the proof of Lemma 6.4.3. -/
inductive TensorCover : Set (A × B) → A × B → Prop
  | left (X : Set A) (b : B) : TensorCover ((·, b) '' X) (sSup X, b)
  | right (a : A) (Y : Set B) : TensorCover ((a, ·) '' Y) (a, sSup Y)

theorem isCoverRel_tensorCover : IsCoverRel (TensorCover (A := A) (B := B)) := by
  rintro _ _ (⟨X, b⟩ | ⟨a, Y⟩) _ ⟨x, hx, rfl⟩
  exacts [⟨le_sSup hx, le_rfl⟩, ⟨le_rfl, le_sSup hx⟩]

namespace TensorIdeal

/-- The set of all `(a, b)` with `a ⊗ b ≤ x`. -/
def below (x : Tensor A B) : TensorIdeal A B where
  carrier := {p | tmul p.1 p.2 ≤ x}
  lower ha hb h := (tmul_mono ha hb).trans h
  sSup_left X b h := (sSup_tmul X b).trans_le (iSup₂_le h)
  sSup_right a Y h := (tmul_sSup a Y).trans_le (iSup₂_le h)

/-- The element `⋁ {a ⊗ b | (a, b) ∈ I}`. -/
def toTensor (I : TensorIdeal A B) : Tensor A B := ⨆ p ∈ I.carrier, tmul p.1 p.2

/-- A set as in Lemma 6.4.3 is a `C`-ideal. -/
def toCIdeal (I : TensorIdeal A B) :
    CIdeal (Coverage.generate (TensorCover (A := A) (B := B))) where
  carrier := I.carrier
  lower _ _ h hp := I.lower h.1 h.2 hp
  closed := by
    rintro _ ⟨c, d⟩ ⟨U, _, ⟨X, b⟩ | ⟨a, Y⟩, h, rfl⟩ H
    · have : (sSup ((c ⊓ ·) '' X), d) ∈ I.carrier := I.sSup_left _ _ <| by
        rintro _ ⟨x, hx, rfl⟩
        refine I.lower le_rfl (le_inf le_rfl h.2) (H ⟨(x, b), ⟨x, hx, rfl⟩, rfl⟩)
      refine I.lower ?_ le_rfl this
      rw [sSup_image, ← inf_sSup_eq]
      exact le_inf le_rfl h.1
    · have : (c, sSup ((d ⊓ ·) '' Y)) ∈ I.carrier := I.sSup_right _ _ <| by
        rintro _ ⟨y, hy, rfl⟩
        refine I.lower (le_inf le_rfl h.1) le_rfl (H ⟨(a, y), ⟨y, hy, rfl⟩, rfl⟩)
      refine I.lower le_rfl ?_ this
      rw [sSup_image, ← inf_sSup_eq]
      exact le_inf le_rfl h.2

end TensorIdeal

/-- The tensor product, in terms of sites: it maps to the frame of `C`-ideals. -/
def tensorToCIdeal :
    FrameHom (Tensor A B) (CIdeal (Coverage.generate (TensorCover (A := A) (B := B)))) :=
  Fr.lift (CIdeal.principal _) <| validates_tensorRel_iff.2 <| by
    have h := CIdeal.transformsCovers_principal
      (C := Coverage.generate (TensorCover (A := A) (B := B)))
    refine ⟨CIdeal.principal_top, CIdeal.principal_inf, fun S b => ?_, fun a S => ?_⟩
    · rw [← h _ _ (Coverage.generate_covers isCoverRel_tensorCover (.left S b)),
        Set.image_image, sSup_image]
    · rw [← h _ _ (Coverage.generate_covers isCoverRel_tensorCover (.right a S)),
        Set.image_image, sSup_image]

theorem tensorToCIdeal_tmul (a : A) (b : B) :
    tensorToCIdeal (tmul a b) = CIdeal.principal _ (a, b) := Fr.lift_of _ _ _

/-- The key fact behind Lemma 6.4.3. -/
theorem TensorIdeal.tmul_le_toTensor_iff (I : TensorIdeal A B) {a : A} {b : B} :
    tmul a b ≤ I.toTensor ↔ (a, b) ∈ I.carrier := by
  refine ⟨fun h => ?_, fun h => le_iSup₂_of_le (a, b) h le_rfl⟩
  have h' := OrderHomClass.mono tensorToCIdeal h
  rw [tensorToCIdeal_tmul, toTensor] at h'
  simp only [map_iSup, tensorToCIdeal_tmul] at h'
  have h'' : CIdeal.principal _ (a, b) ≤ I.toCIdeal :=
    h'.trans (iSup₂_le fun p hp => CIdeal.principal_le.2 hp)
  exact CIdeal.principal_le.1 h''

/-- Every element of a tensor product is the join of the `a ⊗ b` below it. -/
theorem toTensor_below (x : Tensor A B) : (TensorIdeal.below x).toTensor = x := by
  refine le_antisymm (iSup₂_le fun p hp => hp) ?_
  obtain ⟨y, rfl⟩ := Fr.mk_surjective x
  classical
  have key (s : Finset (A × B)) :
      Fr.mk (SymmRel (TensorRel A B)) (s.inf FreeFrame.of) = tmul (s.inf id).1 (s.inf id).2 := by
    induction s using Finset.induction_on with
    | empty => exact (map_top (Fr.mk _)).trans tmul_top_top.symm
    | insert p s _ ih =>
      rw [Finset.inf_insert, map_inf, ih, Finset.inf_insert]
      exact tmul_inf_tmul _ _ _ _
  conv_lhs => rw [FreeFrame.eq_iSup y, map_iSup]
  refine iSup_le fun s => ?_
  rw [key]
  refine le_iSup₂_of_le (f := fun (p : A × B) _ => tmul p.1 p.2) (s.1.inf id) ?_ le_rfl
  change tmul _ _ ≤ _
  rw [← key]
  refine OrderHomClass.mono (Fr.mk _) ?_
  conv_rhs => rw [FreeFrame.eq_iSup y]
  exact le_iSup (fun s : {s : Finset (A × B) // OrderDual.toDual s ∈ y.toLowerSet} =>
    s.1.inf FreeFrame.of) s

theorem iSup_tmul_le (x : Tensor A B) :
    ⨆ p : {p : A × B // tmul p.1 p.2 ≤ x}, tmul p.1.1 p.1.2 = x :=
  iSup_subtype.trans (toTensor_below x)

/-- Lemma 6.4.3. Every element of `A ⊗ B` is `⋁ {a ⊗ b | (a, b) ∈ I}` for a unique `I`
satisfying the conditions of the lemma. -/
def tensorEquivIdeal : Tensor A B ≃ TensorIdeal A B where
  toFun := TensorIdeal.below
  invFun := TensorIdeal.toTensor
  left_inv := toTensor_below
  right_inv I := TensorIdeal.ext (Set.ext fun _ => I.tmul_le_toTensor_iff)

/-- Lemma 6.4.3. -/
theorem existsUnique_tensorIdeal (x : Tensor A B) :
    ∃! I : TensorIdeal A B, ⨆ p ∈ I.carrier, tmul p.1 p.2 = x :=
  ⟨.below x, toTensor_below x, fun _ hI => tensorEquivIdeal.symm.injective
    (hI.trans (toTensor_below x).symm)⟩

end Tensor

namespace TopSystem

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}} {F : TopSystem.{u₂, v₂}}

/-- Definition 6.4.4. The topological product. Using `tensorLift` for satisfaction gives
Theorem 6.4.5 (i), that it is well defined. -/
def prod (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) :
    TopSystem.{max u u₁, max v v₁} where
  pt := D.pt × E.pt
  Ω := Tensor D.Ω E.Ω
  sat p := tensorLift (D.sat p.1) (E.sat p.2)

theorem prod_sat_tmul (x : D.pt) (y : E.pt) (a : D.Ω) (b : E.Ω) :
    (prod D E).sat (x, y) (tmul a b) ↔ D.sat x a ∧ E.sat y b :=
  Iff.of_eq (tensorLift_tmul (D.sat x) (E.sat y) a b)

/-- Satisfaction in the product as stated in Definition 6.4.4. -/
theorem prod_sat_iSup {κ : Type w} (x : D.pt) (y : E.pt) (a : κ → D.Ω) (b : κ → E.Ω) :
    (prod D E).sat (x, y) (⨆ i, tmul (a i) (b i) : Tensor D.Ω E.Ω) ↔
      ∃ i, D.sat x (a i) ∧ E.sat y (b i) := by
  refine (Iff.of_eq (map_iSup (tensorLift (D.sat x) (E.sat y)) _)).trans ?_
  simp

/-- Definition 6.4.4. The first projection. -/
def fst (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) : Hom (prod D E) D where
  pt := Prod.fst
  Ω := tensorInl D.Ω E.Ω
  sat_iff p a := (prod_sat_tmul p.1 p.2 a ⊤).trans (and_iff_left sat_top)

/-- Definition 6.4.4. The second projection. -/
def snd (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) : Hom (prod D E) E where
  pt := Prod.snd
  Ω := tensorInr D.Ω E.Ω
  sat_iff p b := (prod_sat_tmul p.1 p.2 ⊤ b).trans (and_iff_right sat_top)

/-- The map into a product given by its two components. -/
def prodLift (f : Hom F D) (g : Hom F E) : Hom F (prod D E) where
  pt z := (f.pt z, g.pt z)
  Ω := tensorLift f.Ω g.Ω
  sat_iff z c := by
    have : (F.sat z).comp (tensorLift f.Ω g.Ω) = tensorLift (D.sat (f.pt z)) (E.sat (g.pt z)) := by
      refine (existsUnique_tensorLift _ _).unique ⟨?_, ?_⟩
        ⟨tensorLift_comp_inl _ _, tensorLift_comp_inr _ _⟩
      · refine FrameHom.ext fun a => ?_
        change F.sat z ((tensorLift f.Ω g.Ω).comp (tensorInl _ _) a) = _
        rw [tensorLift_comp_inl]
        exact propext (f.sat_iff z a)
      · refine FrameHom.ext fun b => ?_
        change F.sat z ((tensorLift f.Ω g.Ω).comp (tensorInr _ _) b) = _
        rw [tensorLift_comp_inr]
        exact propext (g.sat_iff z b)
    exact Iff.of_eq (DFunLike.congr_fun this c)

@[simp] theorem prodLift_fst (f : Hom F D) (g : Hom F E) : prodLift f g ⨾ fst D E = f :=
  Hom.ext rfl (tensorLift_comp_inl _ _)

@[simp] theorem prodLift_snd (f : Hom F D) (g : Hom F E) : prodLift f g ⨾ snd D E = g :=
  Hom.ext rfl (tensorLift_comp_inr _ _)

theorem prod_hom_ext {h k : Hom F (prod D E)} (h1 : h ⨾ fst D E = k ⨾ fst D E)
    (h2 : h ⨾ snd D E = k ⨾ snd D E) : h = k :=
  Hom.ext (funext fun z => Prod.ext (congrFun (congrArg Hom.pt h1) z)
    (congrFun (congrArg Hom.pt h2) z)) (tensor_hom_ext (congrArg Hom.Ω h1) (congrArg Hom.Ω h2))

/-- Theorem 6.4.5 (ii). The universal property of the topological product. -/
theorem existsUnique_prodLift (f : Hom F D) (g : Hom F E) :
    ∃! h : Hom F (prod D E), h ⨾ fst D E = f ∧ h ⨾ snd D E = g :=
  ⟨prodLift f g, ⟨prodLift_fst f g, prodLift_snd f g⟩, fun _ hk =>
    prod_hom_ext (hk.1.trans (prodLift_fst f g).symm) (hk.2.trans (prodLift_snd f g).symm)⟩

/-- Proposition 6.4.6 (i). Part (ii) is Theorem 6.4.5 for `F` a locale. -/
theorem IsLocalic.prod (hD : D.IsLocalic) (hE : E.IsLocalic) : (TopSystem.prod D E).IsLocalic :=
  have h : Function.Bijective fun p : D.pt × E.pt =>
      (tensorHomEquiv D.Ω E.Ω Prop).symm (Prod.map D.sat E.sat p) :=
    (Equiv.bijective _).comp
      ((isLocalic_iff_bijective.1 hD).prodMap (isLocalic_iff_bijective.1 hE))
  isLocalic_iff_bijective.2 h

/-- Proposition 6.4.7. `Spat (D × E)` has the universal property of the product with respect to
maps from spaces. Spatiality of `D` and `E` is not needed. -/
theorem existsUnique_spat_prod {X : Type w} [TopologicalSpace X] (f : Hom (ofSpace X) D)
    (g : Hom (ofSpace X) E) :
    ∃! h : Hom (ofSpace X) (prod D E).spat,
      h ⨾ (prod D E).spatMap ⨾ fst D E = f ∧ h ⨾ (prod D E).spatMap ⨾ snd D E = g := by
  obtain ⟨h, hh, uniq⟩ := existsUnique_spat_factor (prodLift f g)
  refine ⟨h, ⟨?_, ?_⟩, fun k hk => uniq k (prod_hom_ext ?_ ?_)⟩
  · rw [hh, prodLift_fst]
  · rw [hh, prodLift_snd]
  · rw [hk.1, prodLift_fst]
  · rw [hk.2, prodLift_snd]

section Spaces

variable (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]

theorem isOpen_prod_ofSpace_iff {W : Set (X × Y)} :
    IsOpen (X := (prod (ofSpace X) (ofSpace Y)).pt) W ↔ IsOpen W := by
  constructor
  · rintro ⟨c, rfl⟩
    have e : (prod (ofSpace X) (ofSpace Y)).extent c =
        ⋃ p ∈ (TensorIdeal.below (A := Opens X) (B := Opens Y) c).carrier,
          (p.1 : Set X) ×ˢ (p.2 : Set Y) := by
      ext ⟨x, y⟩
      refine Iff.trans (Iff.of_eq (congrArg ((prod (ofSpace X) (ofSpace Y)).sat (x, y))
        (iSup_tmul_le (A := Opens X) (B := Opens Y) c).symm))
        ((prod_sat_iSup (D := ofSpace X) (E := ofSpace Y) x y _ _).trans ?_)
      exact Iff.trans ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
        Set.mem_iUnion₂.symm
    exact e ▸ isOpen_biUnion fun p _ => p.1.isOpen.prod p.2.isOpen
  · intro hW
    let c : Tensor (Opens X) (Opens Y) :=
      ⨆ p : {p : Opens X × Opens Y // (p.1 : Set X) ×ˢ (p.2 : Set Y) ⊆ W}, tmul p.1.1 p.1.2
    refine ⟨c, Set.ext fun ⟨x, y⟩ => ?_⟩
    refine (prod_sat_iSup (D := ofSpace X) (E := ofSpace Y) x y _ _).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨p, hx, hy⟩
      exact p.2 ⟨hx, hy⟩
    · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := isOpen_prod_iff.1 hW x y h
      exact ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hUV⟩, hx, hy⟩

/-- The product space is the spatialization of the topological product. -/
def spatProdHomeo :
    Homeo (prod (ofSpace X) (ofSpace Y)).spat (ofSpace (X × Y)) :=
  Homeo.ofHomeomorph (X := (prod (ofSpace X) (ofSpace Y)).pt) (Y := X × Y)
    { toFun := _root_.id
      invFun := _root_.id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ⟨fun _ hV => (isOpen_prod_ofSpace_iff X Y).2 hV⟩
      continuous_invFun := ⟨fun _ hV => (isOpen_prod_ofSpace_iff X Y).1 hV⟩ }

end Spaces

end TopSystem

end TopologyViaLogic
