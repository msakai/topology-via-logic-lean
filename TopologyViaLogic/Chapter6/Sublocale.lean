module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Sublocale
public import TopologyViaLogic.Chapter4.Presentation

/-!
# Section 6.2: sublocales

The descriptions of the sublocales of a locale listed in Theorem 6.2.9. We compare each of them
with Mathlib's frame `Nucleus A`:

* (i) homomorphic images up to isomorphism: `frameImageIso`;
* (ii) presentations with extra relations: `surjective_iff_exists_isPresentedBy` and
  `imageLE_iff_completeRel_le`;
* (iii) congruences: `congrIso`;
* (iv) congruence preorders: `congrPreorderIso`;
* (v) `C`-ideals: `cIdealIso`;
* (vi) nuclei: `exists_nucleus_eq_iff` and `isNucleusOf_iff`;
* (vii) sublocales: `exists_range_nucleus_eq_iff`, and Mathlib's `nucleusIsoSublocale`.
-/

@[expose] public section

open Order OrderDual

universe u v w u₁

namespace TopologyViaLogic

variable {A : Type u} [Frame A] {B : Type v} [Frame B] {C : Type w} [Frame C]

section Images

/-- Definition 6.2.1. The preorder on surjections out of `A`: `g` factors through `f`. -/
def ImageLE (f : FrameHom A B) (g : FrameHom A C) : Prop := ∃ h : FrameHom B C, h.comp f = g

theorem ImageLE.refl (f : FrameHom A B) : ImageLE f f := ⟨FrameHom.id _, rfl⟩

theorem ImageLE.trans {E : Type u₁} [Frame E] {f : FrameHom A B} {g : FrameHom A C}
    {k : FrameHom A E} : ImageLE f g → ImageLE g k → ImageLE f k := by
  rintro ⟨h, rfl⟩ ⟨h', rfl⟩
  exact ⟨h'.comp h, rfl⟩

/-- The factorization in Definition 6.2.1 is unique. -/
theorem ImageLE.existsUnique {f : FrameHom A B} (hf : Function.Surjective f) {g : FrameHom A C}
    (h : ImageLE f g) : ∃! h : FrameHom B C, h.comp f = g := by
  obtain ⟨h, rfl⟩ := h
  refine ⟨h, rfl, fun k hk => FrameHom.ext fun b => ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  exact DFunLike.congr_fun hk a

/-- A homomorphism identifying what a surjection `f` identifies factors through `f`. -/
noncomputable def descend (f : FrameHom A B) (hf : Function.Surjective f) (g : FrameHom A C)
    (H : ∀ a b, f a = f b → g a = g b) : FrameHom B C :=
  have key (a) : g (Function.surjInv hf (f a)) = g a := H _ _ (Function.surjInv_eq hf _)
  { toFun := fun b => g (Function.surjInv hf b)
    map_top' := by rw [← map_top f, key, map_top]
    map_inf' := fun b c => by
      obtain ⟨b, rfl⟩ := hf b
      obtain ⟨c, rfl⟩ := hf c
      rw [← map_inf f, key, key, key, map_inf]
    map_sSup' := fun S => by
      rw [← Set.image_preimage_eq S hf, ← map_sSup f, key, map_sSup, Set.image_image]
      simp only [key] }

theorem descend_comp (f : FrameHom A B) (hf : Function.Surjective f) (g : FrameHom A C)
    (H : ∀ a b, f a = f b → g a = g b) : (descend f hf g H).comp f = g :=
  FrameHom.ext fun _ => H _ _ (Function.surjInv_eq hf _)

/-- `f ≤ g` iff the congruence of `f` is contained in that of `g`. -/
theorem imageLE_iff {f : FrameHom A B} (hf : Function.Surjective f) {g : FrameHom A C} :
    ImageLE f g ↔ ∀ a b, f a = f b → g a = g b :=
  ⟨by rintro ⟨h, rfl⟩ a b hab; exact congrArg h hab, fun H => ⟨_, descend_comp f hf g H⟩⟩

/-- `f ≤ g` iff the congruence preorder of `f` is contained in that of `g`. -/
theorem imageLE_iff_le {f : FrameHom A B} (hf : Function.Surjective f) {g : FrameHom A C} :
    ImageLE f g ↔ ∀ a b, f a ≤ f b → g a ≤ g b := by
  refine ⟨?_, fun H => (imageLE_iff hf).2 fun a b hab => ?_⟩
  · rintro ⟨h, rfl⟩ a b hab
    exact OrderHomClass.mono h hab
  · exact le_antisymm (H _ _ hab.le) (H _ _ hab.ge)

/-- Equivalent surjections have isomorphic codomains. -/
theorem ImageLE.exists_orderIso {f : FrameHom A B} (hf : Function.Surjective f)
    {g : FrameHom A C} (hg : Function.Surjective g) (h : ImageLE f g) (h' : ImageLE g f) :
    ∃ e : B ≃o C, ∀ a, e (f a) = g a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', hk'⟩ := h'
  have l : Function.LeftInverse k' k := fun b => by
    obtain ⟨a, rfl⟩ := hf b
    exact DFunLike.congr_fun hk' a
  have r : Function.RightInverse k' k := fun c => by
    obtain ⟨a, rfl⟩ := hg c
    exact congrArg k (l (f a))
  exact ⟨⟨⟨k, k', l, r⟩, fun {b c} =>
    ⟨fun h => l b ▸ l c ▸ OrderHomClass.mono k' h, fun h => OrderHomClass.mono k h⟩⟩, fun _ => rfl⟩

end Images

section Relations

variable {G : Type u₁} {R R' : FreeFrame G → FreeFrame G → Prop} {γ : G → A}

theorem FreeFrame.lift_comp (f : FrameHom A B) (γ : G → A) (a : FreeFrame G) :
    lift (f ∘ γ) a = f (lift γ a) :=
  DFunLike.congr_fun (hom_ext (h := lift (f ∘ γ)) (k := f.comp (lift γ)) fun g => by
    rw [FrameHom.comp_apply, lift_of, lift_of]; rfl) a

theorem IsPresentedBy.exists_lift_eq (hγ : IsPresentedBy R γ) (a : A) :
    ∃ x, FreeFrame.lift γ x = a := by
  obtain ⟨hv, hb⟩ := hγ
  obtain ⟨y, rfl⟩ := hb.2 a
  obtain ⟨x, rfl⟩ := Fr.mk_surjective y
  exact ⟨x, (Fr.lift_mk γ hv x).symm⟩

/-- The set of all relations holding between the generators `γ`. -/
def completeRel (γ : G → A) (a b : FreeFrame G) : Prop := FreeFrame.lift γ a ≤ FreeFrame.lift γ b

/-- If `γ` generates `A`, then `A` is presented by all the relations holding in it. -/
theorem isPresentedBy_completeRel (h : ∀ a, ∃ x, FreeFrame.lift γ x = a) :
    IsPresentedBy (completeRel γ) γ := by
  refine ⟨fun _ _ => _root_.id, ?_, fun a => ?_⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Fr.mk_surjective x
    obtain ⟨y, rfl⟩ := Fr.mk_surjective y
    have hxy' : FreeFrame.lift γ x = FreeFrame.lift γ y :=
      (Fr.lift_mk _ _ x).symm.trans (hxy.trans (Fr.lift_mk _ _ y))
    exact le_antisymm (Fr.mk_le_mk_iff.2 (le_relNucleus hxy'.le))
      (Fr.mk_le_mk_iff.2 (le_relNucleus hxy'.ge))
  · obtain ⟨x, rfl⟩ := h a
    exact ⟨Fr.mk _ x, Fr.lift_mk _ _ x⟩

/-- Proposition 6.2.2, for a given homomorphism `f` out of `A = Fr⟨G | R⟩`: it is surjective iff
it presents its codomain by the same generators and a larger set of relations. -/
theorem surjective_iff_exists_isPresentedBy (hγ : IsPresentedBy R γ) (f : FrameHom A B) :
    Function.Surjective f ↔ ∃ R', R ≤ R' ∧ IsPresentedBy R' (f ∘ γ) := by
  constructor
  · intro hf
    refine ⟨completeRel (f ∘ γ), fun a b hab => ?_, isPresentedBy_completeRel fun b => ?_⟩
    · change FreeFrame.lift _ _ ≤ FreeFrame.lift _ _
      rw [FreeFrame.lift_comp, FreeFrame.lift_comp]
      exact OrderHomClass.mono f (hγ.1 a b hab)
    · obtain ⟨a, rfl⟩ := hf b
      obtain ⟨x, rfl⟩ := hγ.exists_lift_eq a
      exact ⟨x, FreeFrame.lift_comp f γ x⟩
  · rintro ⟨R', -, h'⟩ b
    obtain ⟨x, rfl⟩ := h'.exists_lift_eq b
    exact ⟨_, (FreeFrame.lift_comp f γ x).symm⟩

/-- Adding relations gives a homomorphic image, and adding more gives a smaller one. -/
theorem exists_hom_of_le {δ : G → B} (hγ : IsPresentedBy R γ) (hδ : IsPresentedBy R' δ)
    (h : R ≤ R') : ∃ f : FrameHom A B, f ∘ γ = δ ∧ Function.Surjective f := by
  obtain ⟨f, hf, -⟩ := hγ.existsUnique_lift δ fun a b hab => hδ.1 a b (h a b hab)
  have e : f ∘ γ = δ := funext hf
  exact ⟨f, e, (surjective_iff_exists_isPresentedBy hγ f).2 ⟨R', h, e ▸ hδ⟩⟩

/-- Proposition 6.2.2. The homomorphic images of `Fr⟨G | R⟩` are the frames presented by the same
generators and a larger set of relations. -/
theorem exists_surjective_iff_exists_isPresentedBy (hγ : IsPresentedBy R γ) :
    (∃ f : FrameHom A B, Function.Surjective f) ↔
      ∃ R', R ≤ R' ∧ ∃ δ : G → B, IsPresentedBy R' δ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨R', h, h'⟩ := (surjective_iff_exists_isPresentedBy hγ f).1 hf
    exact ⟨R', h, _, h'⟩
  · rintro ⟨R', h, δ, h'⟩
    obtain ⟨f, -, hf⟩ := exists_hom_of_le hγ h' h
    exact ⟨f, hf⟩

/-- The order on images is inclusion of the complete sets of relations. -/
theorem imageLE_iff_completeRel_le (hγ : IsPresentedBy R γ) {f : FrameHom A B}
    (hf : Function.Surjective f) {g : FrameHom A C} :
    ImageLE f g ↔ completeRel (f ∘ γ) ≤ completeRel (g ∘ γ) := by
  rw [imageLE_iff_le hf]
  constructor
  · intro H a b
    simp only [completeRel, FreeFrame.lift_comp]
    exact H _ _
  · intro H a b
    obtain ⟨x, rfl⟩ := hγ.exists_lift_eq a
    obtain ⟨y, rfl⟩ := hγ.exists_lift_eq b
    have := H x y
    simp only [completeRel, FreeFrame.lift_comp] at this
    exact this

end Relations

section Nuclei

theorem le_kerNucleus_iff {f : FrameHom A B} {a b : A} : a ≤ kerNucleus f b ↔ f a ≤ f b :=
  ⟨fun h => (OrderHomClass.mono f h).trans (map_kerNucleus f b).le, fun h => le_sSup h⟩

/-- `f a = f b` iff the nucleus of `f` identifies `a` and `b`. -/
theorem kerNucleus_eq_iff {f : FrameHom A B} {a b : A} :
    kerNucleus f a = kerNucleus f b ↔ f a = f b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← map_kerNucleus f a, h, map_kerNucleus]
  · exact eq_of_forall_le_iff fun c => by rw [le_kerNucleus_iff, le_kerNucleus_iff, h]

/-- The nucleus of `f` takes `a` to the join of its congruence class. -/
theorem kerNucleus_apply (f : FrameHom A B) (a : A) : kerNucleus f a = sSup {x | f x = f a} :=
  le_antisymm (le_sSup (map_kerNucleus f a)) (sSup_le_sSup fun _ hx => le_of_eq hx)

/-- Proposition 6.2.6. -/
theorem imageLE_iff_kerNucleus_le {f : FrameHom A B} (hf : Function.Surjective f)
    {g : FrameHom A C} : ImageLE f g ↔ kerNucleus f ≤ kerNucleus g := by
  rw [imageLE_iff_le hf]
  constructor
  · exact fun H a => le_kerNucleus_iff.2 (H _ _ (map_kerNucleus f a).le)
  · exact fun H a b hab => le_kerNucleus_iff.1 ((le_kerNucleus_iff.2 hab).trans (H b))

/-- Every nucleus is the nucleus of the surjection onto its set of fixpoints. -/
theorem kerNucleus_restrict (n : Nucleus A) : kerNucleus n.restrict = n := by
  refine Nucleus.ext fun a => eq_of_forall_le_iff fun b => ?_
  rw [le_kerNucleus_iff]
  exact n.giRestrict.gc b (n.restrict a)

theorem restrict_surjective (n : Nucleus A) : Function.Surjective n.restrict :=
  Set.rangeFactorization_surjective

/-- The conditions of Theorem 6.2.7 describe Mathlib's `Nucleus`. -/
theorem exists_nucleus_eq_iff {ν : A → A} :
    (∃ n : Nucleus A, ⇑n = ν) ↔
      (∀ a, a ≤ ν a ∧ ν a = ν (ν a)) ∧ ∀ a b, ν (a ⊓ b) = ν a ⊓ ν b := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨fun a => ⟨n.le_apply, (n.idempotent a).symm⟩, fun _ _ => n.map_inf⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨ν, h2⟩, fun a => (h1 a).2.ge, fun a => (h1 a).1⟩, rfl⟩

/-- Theorem 6.2.7. -/
theorem isNucleusOf_iff {ν : A → A} :
    (∃ (B : Type u) (_ : Frame B) (f : FrameHom A B), Function.Surjective f ∧
        ∀ a, ν a = sSup {x | f x = f a}) ↔
      (∀ a, a ≤ ν a ∧ ν a = ν (ν a)) ∧ ∀ a b, ν (a ⊓ b) = ν a ⊓ ν b := by
  rw [← exists_nucleus_eq_iff]
  constructor
  · rintro ⟨B, _, f, -, h⟩
    exact ⟨kerNucleus f, funext fun a => (kerNucleus_apply f a).trans (h a).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨Set.range n, _, n.restrict, restrict_surjective n, fun a => ?_⟩
    rw [← kerNucleus_apply, kerNucleus_restrict]

end Nuclei

section FrameImages

/-- A homomorphic image of `A`. -/
structure FrameImage (A : Type u) [Frame A] where
  /-- The codomain. -/
  carrier : Type u
  [frame : Frame carrier]
  /-- The surjection. -/
  hom : FrameHom A carrier
  surjective : Function.Surjective hom

attribute [instance] FrameImage.frame

instance : Preorder (FrameImage A) where
  le F F' := ImageLE F.hom F'.hom
  le_refl F := .refl F.hom
  le_trans _ _ _ := .trans

/-- Theorem 6.2.9, (i) and (vi). Homomorphic images up to isomorphism correspond to nuclei. -/
noncomputable def frameImageIso (A : Type u) [Frame A] :
    Antisymmetrization (FrameImage A) (· ≤ ·) ≃o Nucleus A :=
  have key (F F' : FrameImage A) : kerNucleus F.hom ≤ kerNucleus F'.hom ↔ F ≤ F' :=
    (imageLE_iff_kerNucleus_le F.surjective).symm
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (Quotient.lift (fun F : FrameImage A => kerNucleus F.hom) fun F F' h =>
        le_antisymm ((key F F').2 h.1) ((key F' F).2 h.2))
      (by rintro ⟨F⟩ ⟨F'⟩; exact key F F'))
    fun n => ⟨toAntisymmetrization _ ⟨_, n.restrict, restrict_surjective n⟩, kerNucleus_restrict n⟩

end FrameImages

section Congruences

/-- A frame congruence: an equivalence relation that is a subframe of `A × A`. -/
structure IsFrameCongr (r : A → A → Prop) : Prop extends Equivalence r where
  inf : ∀ {a a' b b'}, r a a' → r b b' → r (a ⊓ b) (a' ⊓ b')
  sSup : ∀ P : Set (A × A), (∀ p ∈ P, r p.1 p.2) → r (sSup (Prod.fst '' P)) (sSup (Prod.snd '' P))

/-- The congruence of a frame homomorphism. -/
theorem isFrameCongr_ker (f : FrameHom A B) : IsFrameCongr fun a b => f a = f b where
  refl _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  inf h h' := by rw [map_inf, map_inf, h, h']
  sSup P h := by
    rw [map_sSup, map_sSup, Set.image_image, Set.image_image]
    exact congrArg _ (Set.image_congr h)

namespace IsFrameCongr

variable {r : A → A → Prop} (h : IsFrameCongr r)

include h in
theorem sSup_class (a : A) : r (SupSet.sSup {x | r x a}) a := by
  have := h.sSup ((·, a) '' {x | r x a}) (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  rw [Set.image_image, Set.image_image, Set.image_id',
    Set.Nonempty.image_const ⟨a, h.refl a⟩, sSup_singleton] at this
  exact this

include h in
theorem sSup_class_mono {a b : A} (hab : a ≤ b) :
    SupSet.sSup {x | r x a} ≤ SupSet.sSup {x | r x b} := by
  have := h.sSup {(SupSet.sSup {x | r x a}, a), (b, b)} (by
    rintro _ (rfl | rfl)
    exacts [h.sSup_class a, h.refl b])
  rw [Set.image_pair, Set.image_pair, sSup_pair, sSup_pair, sup_eq_right.2 hab] at this
  exact le_sup_left.trans (le_sSup this)

/-- The nucleus taking each element to the join of its congruence class. -/
def nucleus : Nucleus A where
  toFun a := SupSet.sSup {x | r x a}
  map_inf' a b := le_antisymm
    (le_inf (h.sSup_class_mono inf_le_left) (h.sSup_class_mono inf_le_right))
    (le_sSup (h.inf (h.sSup_class a) (h.sSup_class b)))
  idempotent' a := le_sSup (h.trans (h.sSup_class _) (h.sSup_class a))
  le_apply' a := le_sSup (h.refl a)

theorem nucleus_eq_iff {a b : A} : h.nucleus a = h.nucleus b ↔ r a b := by
  refine ⟨fun e => h.trans (h.symm (h.sSup_class a)) ?_, fun hab => ?_⟩
  · change r (h.nucleus a) b
    rw [e]; exact h.sSup_class b
  · exact congrArg SupSet.sSup (Set.ext fun x =>
      ⟨fun hx => h.trans hx hab, fun hx => h.trans hx (h.symm hab)⟩)

end IsFrameCongr

theorem isFrameCongr_nucleus (n : Nucleus A) : IsFrameCongr fun a b => n a = n b := by
  have := isFrameCongr_ker n.restrict
  simpa only [← kerNucleus_eq_iff, kerNucleus_restrict] using this

theorem Nucleus.le_iff_congr {n m : Nucleus A} :
    n ≤ m ↔ ∀ a b, n a = n b → m a = m b := by
  constructor
  · intro h a b hab
    have key (c) : m (n c) = m c :=
      le_antisymm ((m.monotone (h c)).trans (m.idempotent c).le) (m.monotone n.le_apply)
    rw [← key a, hab, key]
  · exact fun H a => m.le_apply.trans (H _ _ (n.idempotent a)).le

/-- Theorem 6.2.9, (iii) and (vi). Congruences, ordered by inclusion, correspond to nuclei. -/
def congrIso (A : Type u) [Frame A] :
    {r : A → A → Prop // IsFrameCongr r} ≃o Nucleus A where
  toFun r := r.2.nucleus
  invFun n := ⟨fun a b => n a = n b, isFrameCongr_nucleus n⟩
  left_inv r := Subtype.ext (funext fun _ => funext fun _ => propext r.2.nucleus_eq_iff)
  right_inv n := Nucleus.ext fun a => le_antisymm
    (sSup_le fun _ hx => n.le_apply.trans (le_of_eq hx)) (le_sSup (n.idempotent a))
  map_rel_iff' {r s} := by
    change r.2.nucleus ≤ s.2.nucleus ↔ _
    rw [Nucleus.le_iff_congr]
    simp only [IsFrameCongr.nucleus_eq_iff]
    exact Iff.rfl

/-- The conditions of Proposition 6.2.3. -/
structure IsCongrPreorder (r : A → A → Prop) : Prop where
  mono : ∀ {a' a b b'}, a' ≤ a → r a b → b ≤ b' → r a' b'
  sSup_left : ∀ (S : Set A) (b), (∀ a ∈ S, r a b) → r (sSup S) b
  inf_right : ∀ (a) (S : Finset A), (∀ b ∈ S, r a b) → r a (S.inf id)
  trans : ∀ {a b c}, r a b → r b c → r a c
  refl : ∀ a, r a a

theorem isCongrPreorder_ker (f : FrameHom A B) : IsCongrPreorder fun a b => f a ≤ f b where
  mono h h' h'' := (OrderHomClass.mono f h).trans (h'.trans (OrderHomClass.mono f h''))
  sSup_left S b h := by
    rw [map_sSup]; exact sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)
  inf_right a S h := by
    rw [map_finset_inf]; exact Finset.le_inf h
  trans := le_trans
  refl _ := le_rfl

namespace IsCongrPreorder

variable {r : A → A → Prop} (h : IsCongrPreorder r)

include h in
theorem le_sSup_iff {a b : A} : a ≤ sSup {x | r x b} ↔ r a b :=
  ⟨fun hab => h.mono hab (h.sSup_left _ b fun _ hx => hx) le_rfl, fun hab => le_sSup hab⟩

/-- The nucleus of a congruence preorder. -/
def nucleus : Nucleus A where
  toFun a := sSup {x | r x a}
  map_inf' a b := by
    classical
    refine eq_of_forall_le_iff fun c => ?_
    rw [le_inf_iff, h.le_sSup_iff, h.le_sSup_iff, h.le_sSup_iff]
    refine ⟨fun hc => ⟨h.mono le_rfl hc inf_le_left, h.mono le_rfl hc inf_le_right⟩, fun hc => ?_⟩
    simpa using h.inf_right c {a, b} (by simpa using hc)
  idempotent' a := h.le_sSup_iff.2 (h.trans (h.le_sSup_iff.1 le_rfl) (h.le_sSup_iff.1 le_rfl))
  le_apply' a := h.le_sSup_iff.2 (h.refl a)

theorem le_nucleus_iff {a b : A} : a ≤ h.nucleus b ↔ r a b := h.le_sSup_iff

end IsCongrPreorder

theorem isCongrPreorder_nucleus (n : Nucleus A) : IsCongrPreorder fun a b => a ≤ n b := by
  have := isCongrPreorder_ker n.restrict
  simpa only [← le_kerNucleus_iff, kerNucleus_restrict] using this

/-- Theorem 6.2.9, (iv) and (vi). Congruence preorders, ordered by inclusion, correspond to
nuclei. -/
def congrPreorderIso (A : Type u) [Frame A] :
    {r : A → A → Prop // IsCongrPreorder r} ≃o Nucleus A where
  toFun r := r.2.nucleus
  invFun n := ⟨fun a b => a ≤ n b, isCongrPreorder_nucleus n⟩
  left_inv r := Subtype.ext (funext fun _ => funext fun _ => propext r.2.le_nucleus_iff)
  right_inv n := Nucleus.ext fun a => eq_of_forall_le_iff fun _ =>
    (isCongrPreorder_nucleus n).le_nucleus_iff
  map_rel_iff' {r s} := by
    constructor
    · exact fun H a b hab => s.2.le_nucleus_iff.1 ((r.2.le_nucleus_iff.2 hab).trans (H b))
    · exact fun H a => s.2.le_nucleus_iff.2 (H _ _ (r.2.le_nucleus_iff.1 le_rfl))

/-- Proposition 6.2.3. -/
theorem isCongrPreorder_iff {r : A → A → Prop} :
    IsCongrPreorder r ↔ ∃ (B : Type u) (_ : Frame B) (f : FrameHom A B),
      Function.Surjective f ∧ ∀ a b, r a b ↔ f a ≤ f b := by
  constructor
  · intro h
    refine ⟨_, _, h.nucleus.restrict, restrict_surjective _, fun a b => ?_⟩
    rw [← le_kerNucleus_iff, kerNucleus_restrict, h.le_nucleus_iff]
  · rintro ⟨B, _, f, -, h⟩
    have : r = fun a b => f a ≤ f b := funext fun a => funext fun b => propext (h a b)
    exact this ▸ isCongrPreorder_ker f

/-- The congruence preorder of a congruence, and inclusion between them. -/
theorem congr_le_iff_congrPreorder_le {f : FrameHom A B} {g : FrameHom A C} :
    (∀ a b, f a = f b → g a = g b) ↔ ∀ a b, f a ≤ f b → g a ≤ g b := by
  refine ⟨fun H a b hab => ?_, fun H a b hab => le_antisymm (H _ _ hab.le) (H _ _ hab.ge)⟩
  have : g (a ⊔ b) = g b := H _ _ (by rw [map_sup, sup_eq_right.2 hab])
  rw [← this]
  exact OrderHomClass.mono g le_sup_left

end Congruences

section CIdeals

/-- The cover relations preceding Proposition 6.2.4. -/
inductive CongrCover : Set (A × Aᵒᵈ) → A × Aᵒᵈ → Prop
  | sSup (S : Set A) (b : Aᵒᵈ) : CongrCover ((·, b) '' S) (sSup S, b)
  | inf (a : A) (S : Finset A) : CongrCover ((fun b => (a, toDual b)) '' S) (a, toDual (S.inf id))
  | le (a b : A) (h : a ≤ b) : CongrCover ∅ (a, toDual b)
  | cut (a b c : A) : CongrCover {(a, toDual (b ⊔ c)), (a ⊓ b, toDual c)} (a, toDual c)

/-- The first step of the proof of Proposition 6.2.4: these relations form a coverage. -/
def congrCoverage (A : Type u) [Frame A] : Coverage (A × Aᵒᵈ) where
  covers := CongrCover
  le_of_mem := by
    rintro _ _ (⟨S, b⟩ | ⟨a, S⟩ | ⟨a, b, h⟩ | ⟨a, b, c⟩) x hx
    · obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨le_sSup ha, le_rfl⟩
    · obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨le_rfl, toDual_le_toDual.2 (Finset.inf_le (f := id) hb)⟩
    · exact hx.elim
    · rcases hx with rfl | rfl
      · exact ⟨le_rfl, toDual_le_toDual.2 le_sup_right⟩
      · exact ⟨inf_le_left, le_rfl⟩
  stable := by
    classical
    rintro _ _ ⟨c, d⟩ hU ⟨hc, hd⟩
    induction d using OrderDual.rec with | _ d => ?_
    obtain (⟨S, b⟩ | ⟨a, S⟩ | ⟨a, b, h⟩ | ⟨a, b, e⟩) := hU
    · have h1 : sSup ((c ⊓ ·) '' S) = c := by
        rw [sSup_image, ← inf_sSup_eq]; exact inf_eq_left.2 hc
      have := CongrCover.sSup ((c ⊓ ·) '' S) (toDual d)
      rw [h1, Set.image_image] at this
      have hd' : toDual d ≤ b := hd
      have e (x : A) : (c, toDual d) ⊓ (x, b) = (c ⊓ x, toDual d) :=
        Prod.ext rfl (inf_eq_left.2 hd')
      simpa only [Set.image_image, e] using this
    · have h1 : (S.image (d ⊔ ·)).inf id = d := by
        rw [Finset.inf_image]
        exact (Finset.inf_sup_distrib_left S id d).symm.trans (sup_eq_left.2 hd)
      have := CongrCover.inf c (S.image (d ⊔ ·))
      rw [h1, Finset.coe_image, Set.image_image] at this
      have hc' : c ≤ a := hc
      have e (x : A) : (c, toDual d) ⊓ (a, toDual x) = (c, toDual (d ⊔ x)) :=
        Prod.ext (inf_eq_left.2 hc') rfl
      simpa only [Set.image_image, e] using this
    · rw [Set.image_empty]
      exact .le c d (le_trans hc (le_trans h hd))
    · have hc' : c ≤ a := hc
      have hd' : e ≤ d := hd
      have := CongrCover.cut c b d
      have e1 : (c, toDual d) ⊓ (a, toDual (b ⊔ e)) = (c, toDual (b ⊔ d)) := by
        change (c ⊓ a, toDual (d ⊔ (b ⊔ e))) = _
        rw [inf_eq_left.2 hc', sup_left_comm, sup_eq_left.2 hd']
      have e2 : (c, toDual d) ⊓ (a ⊓ b, toDual e) = (c ⊓ b, toDual d) := by
        change (c ⊓ (a ⊓ b), toDual (d ⊔ e)) = _
        rw [← inf_assoc, inf_eq_left.2 hc', sup_eq_left.2 hd']
      rwa [Set.image_pair, e1, e2]

/-- Proposition 6.2.4. The congruence preorders on `A` are the `C`-ideals of `A × Aᵒᵖ`. -/
def cIdealCongrPreorderIso (A : Type u) [Frame A] :
    CIdeal (congrCoverage A) ≃o {r : A → A → Prop // IsCongrPreorder r} where
  toFun I := ⟨fun a b => (a, toDual b) ∈ I,
    { mono := fun h h' h'' => CIdeal.mem_of_le ⟨h, toDual_le_toDual.2 h''⟩ h'
      sSup_left := fun S b h => I.closed _ _ (.sSup S (toDual b)) <| by
        rintro _ ⟨a, ha, rfl⟩; exact h a ha
      inf_right := fun a S h => I.closed _ _ (.inf a S) <| by
        rintro _ ⟨b, hb, rfl⟩; exact h b hb
      trans := fun {a b c} h h' => I.closed _ _ (.cut a b c) <| by
        rintro _ (rfl | rfl)
        · exact CIdeal.mem_of_le (y := (a, toDual b)) ⟨le_rfl, toDual_le_toDual.2 le_sup_left⟩ h
        · exact CIdeal.mem_of_le (y := (b, toDual c)) ⟨inf_le_right, le_rfl⟩ h'
      refl := fun a => I.closed _ _ (.le a a le_rfl) (Set.empty_subset _) }⟩
  invFun r :=
    { carrier := {p | r.1 p.1 (ofDual p.2)}
      lower := fun _ _ h hp => r.2.mono h.1 hp (ofDual_le_ofDual.2 h.2)
      closed := by
        rintro _ _ (⟨S, b⟩ | ⟨a, S⟩ | ⟨a, b, h⟩ | ⟨a, b, c⟩) H
        · exact r.2.sSup_left S _ fun a ha => H ⟨a, ha, rfl⟩
        · exact r.2.inf_right a S fun b hb => H ⟨b, hb, rfl⟩
        · exact r.2.mono h (r.2.refl b) le_rfl
        · have h1 : r.1 a (b ⊔ c) := H (.inl rfl)
          have h2 : r.1 (a ⊓ b) c := H (.inr rfl)
          classical
          have h3 : r.1 a (a ⊓ (b ⊔ c)) := by
            simpa using r.2.inf_right a {a, b ⊔ c} (by simpa using ⟨r.2.refl a, h1⟩)
          refine r.2.trans h3 ?_
          rw [inf_sup_left, ← sSup_pair]
          refine r.2.sSup_left _ _ ?_
          rintro _ (rfl | rfl)
          exacts [h2, r.2.mono inf_le_right (r.2.refl c) le_rfl] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun H p hp => H p.1 (ofDual p.2) hp, fun H a b hab => H hab⟩

/-- Theorem 6.2.9, (v) and (vi). -/
def cIdealIso (A : Type u) [Frame A] : CIdeal (congrCoverage A) ≃o Nucleus A :=
  (cIdealCongrPreorderIso A).trans (congrPreorderIso A)

/-- Corollary 6.2.5. The homomorphic images of `A`, up to isomorphism, form a frame: they are
order-isomorphic to the frame of `C`-ideals. -/
noncomputable def frameImageCIdealIso (A : Type u) [Frame A] :
    Antisymmetrization (FrameImage A) (· ≤ ·) ≃o CIdeal (congrCoverage A) :=
  (frameImageIso A).trans (cIdealIso A).symm

end CIdeals

section Sublocales

/-- The sublocale of a nucleus is its set of fixpoints. -/
theorem range_eq_fixpoints (n : Nucleus A) : Set.range n = {a | n a = a} :=
  Set.ext fun _ => Nucleus.mem_range

/-- Joins in a sublocale are obtained by applying the nucleus to joins in `A`. -/
theorem coe_sSup_range (n : Nucleus A) (X : Set (Set.range n)) :
    ((sSup X : Set.range n) : A) = n (sSup (Subtype.val '' X)) := by
  have h : n.restrict (sSup (Subtype.val '' X)) = sSup X := by
    rw [map_sSup, Set.image_image]
    exact congrArg sSup ((Set.image_congr fun x _ => n.giRestrict.l_u_eq x).trans (Set.image_id' X))
  exact (congrArg Subtype.val h).symm

/-- Finite meets in a sublocale are those of `A`. -/
theorem coe_inf_range (n : Nucleus A) (x y : Set.range n) :
    ((x ⊓ y : Set.range n) : A) = x.1 ⊓ y.1 := n.giRestrict.gc.u_inf

theorem coe_top_range (n : Nucleus A) : ((⊤ : Set.range n) : A) = ⊤ := n.giRestrict.gc.u_top

/-- Proposition 6.2.8 (i). -/
theorem nucleus_le_iff_range_subset {n m : Nucleus A} : n ≤ m ↔ Set.range m ⊆ Set.range n :=
  Nucleus.range_subset_range.symm

/-- Proposition 6.2.8 (ii). -/
theorem exists_range_nucleus_eq_iff {S : Set A} :
    (∃ n : Nucleus A, Set.range n = S) ↔
      (∀ X ⊆ S, sInf X ∈ S) ∧ ∀ a, ∀ x ∈ S, a ⇨ x ∈ S := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n.toSublocale.sInf_mem', n.toSublocale.himp_mem'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(⟨S, h1, h2⟩ : Sublocale A).toNucleus, Sublocale.range_toNucleus⟩

end Sublocales

end TopologyViaLogic
