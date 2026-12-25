module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.GroupTheory.Congruence.Basic
public import TopologyViaLogic.Chapter9.Spectral

/-!
# Section 12.2: quantales

A quantale is a complete lattice with a monoid structure whose multiplication distributes over all
joins (Definition 12.2.1). This is expressed with Mathlib's class `IsQuantale`. The universal frame
over a quantale is constructed as a quotient, and a coherent quantale whose unit is its greatest
element has a spectral locale (Theorem 12.2.7).
-/

@[expose] public section

open Order

universe u v w

namespace TopologyViaLogic

/-- Definition 12.2.1: quantale homomorphisms preserve all joins and finite products. -/
structure QuantaleHom (A : Type u) (B : Type v) [Monoid A] [CompleteLattice A] [Monoid B]
    [CompleteLattice B] extends A →* B where
  map_sSup' : ∀ S : Set A, toFun (sSup S) = sSup (toFun '' S)

namespace QuantaleHom

variable {A : Type u} {B : Type v} [Monoid A] [CompleteLattice A] [Monoid B] [CompleteLattice B]

instance : FunLike (QuantaleHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (QuantaleHom A B) A B where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

@[ext] theorem ext {f g : QuantaleHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

instance : sSupHomClass (QuantaleHom A B) A B where
  map_sSup f := f.map_sSup'

end QuantaleHom

section Basic

variable {A : Type u} [Monoid A] [CompleteLattice A] [IsQuantale A]

/-- Proposition 12.2.2 (i). -/
theorem quantale_mul_le_mul {a b c d : A} (h : a ≤ b) (h' : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := by
    rw [← sup_eq_right.2 h, Quantale.sup_mul_distrib]; exact le_sup_left
  have h2 : b * c ≤ b * d := by
    rw [← sup_eq_right.2 h', Quantale.mul_sup_distrib]; exact le_sup_left
  exact h1.trans h2

/-- Proposition 12.2.2 (ii). The products of a quantale are its meets iff its unit is the greatest
element and its multiplication is idempotent. -/
theorem mul_eq_inf_iff : (∀ a b : A, a * b = a ⊓ b) ↔ (1 : A) = ⊤ ∧ ∀ a : A, a * a = a := by
  constructor
  · intro h
    exact ⟨by simpa using (h 1 ⊤).symm, fun a => by rw [h, inf_idem]⟩
  · rintro ⟨h1, h⟩ a b
    have ht (x : A) : x ≤ 1 := h1 ▸ le_top
    refine le_antisymm (le_inf ?_ ?_) ?_
    · simpa using quantale_mul_le_mul le_rfl (ht b) (a := a)
    · simpa using quantale_mul_le_mul (ht a) le_rfl (c := b)
    · rw [← h (a ⊓ b)]
      exact quantale_mul_le_mul inf_le_left inf_le_right

/-- Proposition 12.2.2 (ii): such a quantale is a frame. -/
@[instance_reducible]
def frameOfMulEqInf (h : ∀ a b : A, a * b = a ⊓ b) : Frame A :=
  .ofMinimalAxioms ⟨fun a S => by simp_rw [← h, mul_sSup_distrib]; rfl⟩

/-- A frame is a quantale, with its meets as products. This is not a global instance. -/
@[instance_reducible]
def frameMonoid (F : Type v) [Frame F] : Monoid F where
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq

end Basic

attribute [local instance] frameMonoid

section FrameTarget

variable {A : Type u} [Monoid A] [CompleteLattice A] {F : Type v} [Frame F]

theorem frame_mul_def (a b : F) : a * b = a ⊓ b := rfl

theorem frame_one_def : (1 : F) = ⊤ := rfl

instance : IsQuantale F where
  mul_sSup_distrib _ _ := inf_sSup_eq
  sSup_mul_distrib _ _ := sSup_inf_eq

theorem QuantaleHom.map_mul_frame (f : QuantaleHom A F) (a b : A) : f (a * b) = f a ⊓ f b :=
  map_mul f a b

theorem QuantaleHom.map_one_frame (f : QuantaleHom A F) : f 1 = ⊤ := map_one f

/-- A frame homomorphism after a quantale homomorphism. -/
def _root_.FrameHom.compQuantale {G : Type w} [Frame G] (g : FrameHom F G) (f : QuantaleHom A F) :
    QuantaleHom A G where
  toFun a := g (f a)
  map_one' := by rw [f.map_one_frame, map_top]; rfl
  map_mul' a b := by rw [f.map_mul_frame, map_inf]; rfl
  map_sSup' S := by rw [map_sSup, map_sSup, Set.image_image]

@[simp] theorem _root_.FrameHom.compQuantale_apply {G : Type w} [Frame G] (g : FrameHom F G)
    (f : QuantaleHom A F) (a : A) : g.compQuantale f a = g (f a) := rfl

end FrameTarget

/-- A quantale congruence is an equivalence relation that respects products and all joins. -/
structure QuantaleCon (A : Type u) [Monoid A] [CompleteLattice A] extends Con A where
  iSup' : ∀ {ι : Type u} (f g : ι → A), (∀ i, toCon (f i) (g i)) → toCon (⨆ i, f i) (⨆ i, g i)

namespace QuantaleCon

variable {A : Type u} [Monoid A] [CompleteLattice A] (c : QuantaleCon A)

theorem sup {a a' b b' : A} (h : c.toCon a a') (h' : c.toCon b b') :
    c.toCon (a ⊔ b) (a' ⊔ b') := by
  have := c.iSup' (fun i : ULift Bool => cond i.down a b) (fun i => cond i.down a' b')
    (by rintro ⟨_ | _⟩ <;> assumption)
  simpa [iSup_ulift, iSup_bool_eq] using this

/-- The equivalence classes of a quantale congruence. -/
def Quotient : Type u := c.toCon.Quotient

namespace Quotient

instance : Monoid c.Quotient := inferInstanceAs (Monoid c.toCon.Quotient)

variable {c}

/-- The class `[a]`. -/
def mk (a : A) : c.Quotient := (a : c.toCon.Quotient)

theorem mk_surjective : Function.Surjective (mk (c := c)) := Con.mk'_surjective

theorem mk_eq {a b : A} : mk (c := c) a = mk b ↔ c.toCon a b := c.toCon.eq

theorem mk_mul (a b : A) : mk (c := c) (a * b) = mk a * mk b := rfl

theorem mk_one : mk (c := c) 1 = 1 := rfl

instance : LE c.Quotient := ⟨fun x y => ∃ a b, mk a = x ∧ mk b = y ∧ a ≤ b⟩

theorem mk_mono {a b : A} (h : a ≤ b) : mk (c := c) a ≤ mk b := ⟨a, b, rfl, rfl, h⟩

theorem mk_le_mk {a b : A} : mk (c := c) a ≤ mk b ↔ c.toCon (a ⊔ b) b := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    have := c.sup (mk_eq.1 ha) (mk_eq.1 hb)
    rw [sup_eq_right.2 h] at this
    exact c.trans (c.symm this) (mk_eq.1 hb)
  · intro h
    rw [← mk_eq.2 h]
    exact mk_mono le_sup_left

instance : PartialOrder c.Quotient where
  le_refl x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    exact mk_mono le_rfl
  le_trans x y z hxy hyz := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    obtain ⟨d, rfl⟩ := mk_surjective z
    rw [mk_le_mk] at *
    have h1 := c.sup hxy (c.refl d)
    have h2 := c.sup (c.refl a) hyz
    rw [← sup_assoc] at h2
    exact c.trans (c.symm h2) (c.trans h1 hyz)
  le_antisymm x y hxy hyx := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    rw [mk_le_mk] at *
    rw [sup_comm] at hyx
    exact mk_eq.2 (c.trans (c.symm hyx) hxy)

theorem isLUB_mk (T : Set A) : IsLUB (mk (c := c) '' T) (mk (sSup T)) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact mk_mono (le_sSup ha)
  · intro y hy
    obtain ⟨b, rfl⟩ := mk_surjective y
    have h := c.iSup' (fun a : T => a.1 ⊔ b) (fun _ => b) fun a => mk_le_mk.1 (hy ⟨a, a.2, rfl⟩)
    have h := c.sup h (c.refl b)
    have e1 : (⨆ a : T, a.1 ⊔ b) ⊔ b = sSup T ⊔ b := by
      rw [sSup_eq_iSup']
      refine le_antisymm (sup_le (iSup_le fun a => ?_) le_sup_right)
        (sup_le (iSup_le fun a => ?_) le_sup_right)
      · exact sup_le_sup_right (le_iSup (fun a : T => a.1) a) b
      · exact (le_sup_left.trans (le_iSup (fun a : T => a.1 ⊔ b) a)).trans le_sup_left
    have e2 : (⨆ _ : T, b) ⊔ b = b := sup_eq_right.2 (iSup_le fun _ => le_rfl)
    rw [e1, e2] at h
    exact mk_le_mk.2 h

instance : SupSet c.Quotient := ⟨fun S => mk (sSup {a | mk a ∈ S})⟩

instance : CompleteLattice c.Quotient := completeLatticeOfSup _ fun S => by
  have := isLUB_mk (c := c) {a | mk a ∈ S}
  rwa [show mk '' {a | mk (c := c) a ∈ S} = S from Set.image_preimage_eq S mk_surjective] at this

theorem mk_sSup (T : Set A) : mk (c := c) (sSup T) = sSup (mk '' T) := (isLUB_mk T).sSup_eq.symm

/-- The projection to the quotient, a quantale homomorphism. -/
def mkHom (c : QuantaleCon A) : QuantaleHom A c.Quotient where
  toFun := mk
  map_one' := rfl
  map_mul' _ _ := rfl
  map_sSup' := mk_sSup

@[simp] theorem mkHom_apply (a : A) : mkHom c a = mk a := rfl

instance [IsQuantale A] : IsQuantale c.Quotient where
  mul_sSup_distrib x S := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨T, rfl⟩ := mk_surjective.image_surjective S
    rw [← mk_sSup, ← mk_mul, mul_sSup_distrib, iSup_image, ← sSup_image, mk_sSup, sSup_image,
      iSup_image]
    rfl
  sSup_mul_distrib S x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨T, rfl⟩ := mk_surjective.image_surjective S
    rw [← mk_sSup, ← mk_mul, sSup_mul_distrib, iSup_image, ← sSup_image, mk_sSup, sSup_image,
      iSup_image]
    rfl

end Quotient

/-- The congruences whose quotient is a frame: they make every element at most `1`, and
multiplication idempotent. -/
def IsFrameCon : Prop := (∀ a : A, c.toCon (a ⊔ 1) 1) ∧ ∀ a : A, c.toCon (a * a) a

/-- A quantale quotient `A/≡` is a frame, with products as meets, iff `a ∨ 1 ≡ 1` and `a·a ≡ a`
for all `a`. -/
theorem isFrameCon_iff [IsQuantale A] :
    c.IsFrameCon ↔ ∀ x y : c.Quotient, x * y = x ⊓ y := by
  rw [mul_eq_inf_iff, IsFrameCon]
  refine and_congr ⟨fun h => ?_, fun h a => ?_⟩ ⟨fun h x => ?_, fun h a => ?_⟩
  · refine top_unique ?_
    obtain ⟨a, ha⟩ := Quotient.mk_surjective (⊤ : c.Quotient)
    rw [← ha, ← Quotient.mk_one]
    exact Quotient.mk_le_mk.2 (h a)
  · rw [← Quotient.mk_le_mk, Quotient.mk_one, h]
    exact le_top
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
    exact Quotient.mk_eq.2 (h a)
  · exact Quotient.mk_eq.1 (h (Quotient.mk a))

end QuantaleCon

/-- The congruence of the pairs of elements identified by a quantale homomorphism. -/
def QuantaleHom.ker {A : Type u} {B : Type v} [Monoid A] [CompleteLattice A] [Monoid B]
    [CompleteLattice B] (f : QuantaleHom A B) : QuantaleCon A where
  toCon := Con.ker f
  iSup' g h H := by
    change f _ = f _
    rw [map_iSup, map_iSup]
    exact iSup_congr H

section FrameQuotient

variable (A : Type u) [Monoid A] [CompleteLattice A]

/-- The congruence `≡Fr`, the intersection of all congruences whose quotient is a frame. -/
def frameCon : QuantaleCon A where
  r a b := ∀ c : QuantaleCon A, c.IsFrameCon → c.toCon a b
  iseqv := ⟨fun a c _ => c.refl a, fun h c hc => c.symm (h c hc),
    fun h h' c hc => c.trans (h c hc) (h' c hc)⟩
  mul' h h' c hc := c.mul (h c hc) (h' c hc)
  iSup' f g h c hc := c.iSup' f g fun i => h i c hc

theorem isFrameCon_frameCon : (frameCon A).IsFrameCon :=
  ⟨fun a _ hc => hc.1 a, fun a _ hc => hc.2 a⟩

/-- The universal frame `A/≡Fr` over a quantale. -/
def FrameQuotient : Type u := (frameCon A).Quotient

instance [IsQuantale A] : Frame (FrameQuotient A) :=
  frameOfMulEqInf (A := (frameCon A).Quotient)
    ((frameCon A).isFrameCon_iff.1 (isFrameCon_frameCon A))

variable {A} [IsQuantale A]

namespace FrameQuotient

/-- The class `[a]` of an element in the universal frame, as a quantale homomorphism. -/
def mk : QuantaleHom A (FrameQuotient A) where
  toFun := QuantaleCon.Quotient.mk (c := frameCon A)
  map_one' := (mul_eq_inf_iff.1 ((frameCon A).isFrameCon_iff.1 (isFrameCon_frameCon A))).1
  map_mul' a b := (frameCon A).isFrameCon_iff.1 (isFrameCon_frameCon A)
    (QuantaleCon.Quotient.mk a) (QuantaleCon.Quotient.mk b)
  map_sSup' := QuantaleCon.Quotient.mk_sSup

theorem mk_surjective : Function.Surjective (mk (A := A)) := QuantaleCon.Quotient.mk_surjective

theorem mk_eq {a b : A} : mk a = mk b ↔ (frameCon A).toCon a b := QuantaleCon.Quotient.mk_eq

@[simp] theorem mk_mul (a b : A) : mk (a * b) = mk a ⊓ mk b := mk.map_mul_frame a b

@[simp] theorem mk_one : mk (1 : A) = ⊤ := mk.map_one_frame

@[simp] theorem mk_pow (a : A) : ∀ n : ℕ, n ≠ 0 → mk (a ^ n) = mk a
  | 1, _ => by rw [pow_one]
  | n + 2, _ => by rw [pow_succ, mk_mul, mk_pow a (n + 1) (by lia), inf_idem]

theorem le_mk_pow (a : A) (n : ℕ) : mk a ≤ mk (a ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [mk_pow a n hn]

variable {F : Type v} [Frame F]

omit [IsQuantale A] in
theorem isFrameCon_ker (f : QuantaleHom A F) : f.ker.IsFrameCon :=
  ⟨fun a => by
    change f _ = f _
    rw [map_sup, f.map_one_frame, sup_top_eq], fun a => by
    change f _ = f _
    rw [f.map_mul_frame, inf_idem]⟩

omit [IsQuantale A] in
theorem frameCon_le_ker (f : QuantaleHom A F) : (frameCon A).toCon ≤ Con.ker f.toMonoidHom :=
  fun {_ _} h => h f.ker (isFrameCon_ker f)

/-- The function underlying `FrameQuotient.lift`. -/
def liftFun (f : QuantaleHom A F) : FrameQuotient A → F :=
  Con.lift (frameCon A).toCon f.toMonoidHom (frameCon_le_ker f)

theorem liftFun_mk (f : QuantaleHom A F) (a : A) : liftFun f (mk a) = f a := rfl

/-- A quantale homomorphism to a frame factors through the universal frame. -/
def lift (f : QuantaleHom A F) : FrameHom (FrameQuotient A) F where
  toFun := liftFun f
  map_inf' x y := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    rw [← mk_mul, liftFun_mk, liftFun_mk, liftFun_mk, f.map_mul_frame]
  map_top' := by rw [← mk_one, liftFun_mk, f.map_one_frame]
  map_sSup' S := by
    obtain ⟨T, rfl⟩ := mk_surjective.image_surjective S
    rw [← map_sSup, liftFun_mk, map_sSup, Set.image_image]
    rfl

@[simp] theorem lift_mk (f : QuantaleHom A F) (a : A) : lift f (mk a) = f a := rfl

/-- The universal property of `A/≡Fr`: quantale homomorphisms from `A` to a frame factor uniquely
through it. -/
def homEquiv : FrameHom (FrameQuotient A) F ≃ QuantaleHom A F where
  toFun g := g.compQuantale mk
  invFun := lift
  left_inv g := FrameHom.ext fun x => by
    obtain ⟨a, rfl⟩ := mk_surjective x
    rfl
  right_inv f := rfl

@[simp] theorem homEquiv_apply (g : FrameHom (FrameQuotient A) F) (a : A) :
    homEquiv g a = g (mk a) := rfl

/-- The elements whose class lies in a directed set form a directed set. -/
theorem directedOn_preimage_mk {S : Set (FrameQuotient A)} (hd : DirectedOn (· ≤ ·) S) :
    DirectedOn (· ≤ ·) {a | mk a ∈ S} := by
  intro b hb c hc
  obtain ⟨y, hy, h1, h2⟩ := hd _ hb _ hc
  obtain ⟨d, rfl⟩ := mk_surjective y
  refine ⟨b ⊔ c ⊔ d, ?_, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left⟩
  change mk _ ∈ S
  rwa [map_sup, map_sup, sup_eq_right.2 (sup_le h1 h2)]

end FrameQuotient

end FrameQuotient

section Prime

variable {A : Type u} [Monoid A] [CompleteLattice A]

/-- Definition 12.2.4: prime elements of a quantale. -/
def IsQuantalePrime (p : A) : Prop := ∀ l : List A, l.prod ≤ p ↔ ∃ a ∈ l, a ≤ p

/-- The crucial cases of primality are the empty and the binary products. -/
theorem isQuantalePrime_iff {p : A} :
    IsQuantalePrime p ↔ ¬ 1 ≤ p ∧ ∀ a b, a * b ≤ p ↔ a ≤ p ∨ b ≤ p := by
  constructor
  · intro h
    exact ⟨by simpa using h [], fun a b => by simpa using h [a, b]⟩
  · rintro ⟨h1, h⟩ l
    induction l with
    | nil => simpa using h1
    | cons a l ih => simp [h, ih]

/-- The point given by a prime element: `a` holds iff `a ≰ p`. -/
def homOfPrime (p : A) (hp : IsQuantalePrime p) : QuantaleHom A Prop where
  toFun a := ¬ a ≤ p
  map_one' := eq_true (isQuantalePrime_iff.1 hp).1
  map_mul' a b := propext (by
    change _ ↔ ¬ a ≤ p ∧ ¬ b ≤ p
    rw [(isQuantalePrime_iff.1 hp).2, not_or])
  map_sSup' S := propext (by
    rw [sSup_image, iSup_Prop_eq]
    simp [sSup_le_iff])

@[simp] theorem homOfPrime_apply {p : A} (hp : IsQuantalePrime p) (a : A) :
    homOfPrime p hp a ↔ ¬ a ≤ p := Iff.rfl

/-- The prime element given by a point: the join of the elements that do not hold. -/
def primeOfHom (x : QuantaleHom A Prop) : A := sSup {a | ¬ x a}

theorem le_primeOfHom_iff (x : QuantaleHom A Prop) {a : A} : a ≤ primeOfHom x ↔ ¬ x a := by
  refine ⟨fun h hx => ?_, fun h => le_sSup h⟩
  have : x (primeOfHom x) := (OrderHomClass.mono x h : x a ≤ x (primeOfHom x)) hx
  rw [primeOfHom, map_sSup, sSup_image, iSup_Prop_eq] at this
  simp at this

theorem isQuantalePrime_primeOfHom (x : QuantaleHom A Prop) : IsQuantalePrime (primeOfHom x) := by
  refine isQuantalePrime_iff.2 ⟨?_, fun a b => ?_⟩
  · rw [le_primeOfHom_iff, not_not, x.map_one_frame]
    trivial
  · rw [le_primeOfHom_iff, le_primeOfHom_iff, le_primeOfHom_iff, x.map_mul_frame, ← not_and_or]
    rfl

/-- Proposition 12.2.5 (i): prime elements correspond to quantale homomorphisms to `2`. -/
def primeEquiv : {p : A // IsQuantalePrime p} ≃ QuantaleHom A Prop where
  toFun p := homOfPrime p.1 p.2
  invFun x := ⟨primeOfHom x, isQuantalePrime_primeOfHom x⟩
  left_inv p := Subtype.ext <| eq_of_forall_le_iff fun a => by
    rw [le_primeOfHom_iff, homOfPrime_apply, not_not]
  right_inv x := QuantaleHom.ext fun a => propext (by
    rw [homOfPrime_apply, le_primeOfHom_iff, not_not])

variable [IsQuantale A]

/-- The locale of the universal frame over a quantale. -/
def TopSystem.quantaleSpectrum (A : Type u) [Monoid A] [CompleteLattice A] [IsQuantale A] :
    TopSystem.{u, u} := ofFrame (FrameQuotient A)

/-- Proposition 12.2.5 (i): quantale homomorphisms to `2` are the points of the locale of the
universal frame. -/
def quantalePointEquiv : QuantaleHom A Prop ≃ (TopSystem.quantaleSpectrum A).pt :=
  FrameQuotient.homEquiv.symm

theorem sat_quantalePointEquiv (x : QuantaleHom A Prop) (a : A) :
    (TopSystem.quantaleSpectrum A).sat (quantalePointEquiv x) (FrameQuotient.mk a) ↔ x a := Iff.rfl

/-- The points of the spectrum are the prime elements. -/
def primePointEquiv : {p : A // IsQuantalePrime p} ≃ (TopSystem.quantaleSpectrum A).pt :=
  primeEquiv.trans quantalePointEquiv

theorem sat_primePointEquiv (p : {p : A // IsQuantalePrime p}) (a : A) :
    (TopSystem.quantaleSpectrum A).sat (primePointEquiv p) (FrameQuotient.mk a) ↔ ¬ a ≤ p.1 :=
  Iff.rfl

end Prime

section HofmannMislove

variable {A : Type u} [Monoid A] [CompleteLattice A]

/-- Functions from a quantale to `2` that preserve finite products and directed joins. -/
structure IsQuantaleFilter (F : A → Prop) : Prop where
  one : F 1
  mul_iff : ∀ a b, F (a * b) ↔ F a ∧ F b
  sSup_iff : ∀ S : Set A, S.Nonempty → DirectedOn (· ≤ ·) S → (F (sSup S) ↔ ∃ a ∈ S, F a)

theorem IsQuantaleFilter.mono {F : A → Prop} (hF : IsQuantaleFilter F) {a b : A} (h : a ≤ b)
    (ha : F a) : F b := by
  have := (hF.sSup_iff {a, b} ⟨a, by simp⟩ (by
    intro x hx y hy
    have hle : ∀ z ∈ ({a, b} : Set A), z ≤ b := by
      rintro z (rfl | rfl)
      exacts [h, le_rfl]
    exact ⟨b, by simp, hle x hx, hle y hy⟩)).2
    ⟨a, by simp, ha⟩
  rwa [sSup_pair, sup_eq_right.2 h] at this

variable [IsQuantale A]

/-- The heart of Proposition 12.2.5 (ii): an element outside `F` lies below a prime element
outside `F`. -/
theorem IsQuantaleFilter.exists_prime {F : A → Prop} (hF : IsQuantaleFilter F) {c : A}
    (hc : ¬ F c) : ∃ p, IsQuantalePrime p ∧ c ≤ p ∧ ¬ F p := by
  obtain ⟨p, hcp, hp⟩ := zorn_le_nonempty₀ {a | ¬ F a} (fun T hT hch b hb => by
    refine ⟨sSup T, fun h => ?_, fun c hc => le_sSup hc⟩
    obtain ⟨c, hc, hcF⟩ := (hF.sSup_iff T ⟨b, hb⟩ hch.directedOn).1 h
    exact hT hc hcF) c hc
  have hpF : ¬ F p := hp.1
  have hmax {b : A} (hb : ¬ b ≤ p) : F (b ⊔ p) := by
    by_contra h
    exact hb (le_sup_left.trans (hp.2 h le_sup_right))
  have htop : ⊤ * p * ⊤ ≤ p := by
    refine hp.2 (fun h : F (⊤ * p * ⊤) => hpF ?_) ?_
    · rw [hF.mul_iff, hF.mul_iff] at h
      exact h.1.2
    · have := quantale_mul_le_mul (quantale_mul_le_mul (le_top (a := (1 : A))) (le_refl p))
        (le_top (a := (1 : A)))
      simpa using this
  have hl (a : A) : a * p ≤ p := by
    have := quantale_mul_le_mul (quantale_mul_le_mul (le_top (a := a)) (le_refl p))
      (le_top (a := (1 : A)))
    exact le_trans (by simpa using this) htop
  have hr (a : A) : p * a ≤ p := by
    have := quantale_mul_le_mul (quantale_mul_le_mul (le_top (a := (1 : A))) (le_refl p))
      (le_top (a := a))
    exact le_trans (by simpa using this) htop
  refine ⟨p, isQuantalePrime_iff.2 ⟨fun h => hpF (hF.mono h hF.one), fun a b =>
    ⟨fun hab => ?_, ?_⟩⟩, hcp, hpF⟩
  · by_contra! h
    refine hpF (hF.mono ?_ ((hF.mul_iff _ _).2 ⟨hmax h.1, hmax h.2⟩))
    rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
    exact sup_le (sup_le hab (hl a)) (sup_le (hr b) (hl p))
  · rintro (h | h)
    · exact (quantale_mul_le_mul h le_rfl).trans (hr b)
    · exact (quantale_mul_le_mul le_rfl h).trans (hl a)

/-- Proposition 12.2.5 (ii), the Hofmann-Mislove Theorem for quantales. -/
theorem IsQuantaleFilter.iff_forall_point {F : A → Prop} (hF : IsQuantaleFilter F) (a : A) :
    F a ↔ ∀ x : QuantaleHom A Prop, (∀ b, F b → x b) → x a := by
  refine ⟨fun h x hx => hx a h, fun h => ?_⟩
  by_contra ha
  obtain ⟨p, hp, hap, hpF⟩ := hF.exists_prime ha
  exact h (homOfPrime p hp) (fun b hb hbp => hpF (hF.mono hbp hb)) hap

theorem IsQuantaleFilter.of_mk_le {F : A → Prop} (hF : IsQuantaleFilter F) {a b : A}
    (h : FrameQuotient.mk a ≤ FrameQuotient.mk b) (ha : F a) : F b := by
  rw [hF.iff_forall_point] at ha ⊢
  intro x hx
  exact (OrderHomClass.mono (FrameQuotient.lift x) h :
    FrameQuotient.lift x _ ≤ FrameQuotient.lift x _) (ha x hx)

/-- Proposition 12.2.5 (iii): functions to `2` that preserve products and directed joins correspond
to Scott open filters of the universal frame. -/
def quantaleFilterEquiv : {F : A → Prop // IsQuantaleFilter F} ≃
    {G : Set (FrameQuotient A) // IsScottOpenFilter G} where
  toFun F := ⟨{x | ∃ a, FrameQuotient.mk a = x ∧ F.1 a},
    { toIsFilter := by
        refine .of_inf ?_ ⟨1, FrameQuotient.mk_one, F.2.one⟩ ?_
        · rintro _ y h ⟨a, rfl, ha⟩
          obtain ⟨b, rfl⟩ := FrameQuotient.mk_surjective y
          exact ⟨b, rfl, F.2.of_mk_le h ha⟩
        · rintro _ ⟨a, rfl, ha⟩ _ ⟨b, rfl, hb⟩
          exact ⟨a * b, FrameQuotient.mk_mul a b, (F.2.mul_iff a b).2 ⟨ha, hb⟩⟩
      exists_mem_of_directed := by
        rintro S ⟨x, hx⟩ hd ⟨a, ha, haF⟩
        let T : Set A := {b | FrameQuotient.mk b ∈ S}
        have hT : FrameQuotient.mk (sSup T) = sSup S := by
          rw [map_sSup]
          exact congrArg sSup (Set.image_preimage_eq S FrameQuotient.mk_surjective)
        have hF : F.1 (sSup T) := F.2.of_mk_le (ha.trans hT.symm).le haF
        obtain ⟨b, hb⟩ := FrameQuotient.mk_surjective x
        obtain ⟨c, hc, hcF⟩ := (F.2.sSup_iff T ⟨b, by rwa [← hb] at hx⟩
          (FrameQuotient.directedOn_preimage_mk hd)).1 hF
        exact ⟨_, hc, c, rfl, hcF⟩ }⟩
  invFun G := ⟨fun a => FrameQuotient.mk a ∈ G.1,
    { one := by
        rw [FrameQuotient.mk_one]
        exact G.2.top_mem
      mul_iff a b := by
        rw [FrameQuotient.mk_mul]
        exact ⟨fun h => ⟨G.2.upper inf_le_left h, G.2.upper inf_le_right h⟩,
          fun h => G.2.inf_mem h.1 h.2⟩
      sSup_iff S hS hd := by
        refine ⟨fun h => ?_, fun ⟨a, ha, h⟩ =>
          G.2.upper (OrderHomClass.mono FrameQuotient.mk (le_sSup ha)) h⟩
        rw [map_sSup] at h
        obtain ⟨_, ⟨a, ha, rfl⟩, haG⟩ := G.2.exists_mem_of_directed _ (hS.image _)
          (hd.image_of_monotone (OrderHomClass.mono FrameQuotient.mk)) h
        exact ⟨a, ha, haG⟩ }⟩
  left_inv F := Subtype.ext <| funext fun a => propext
    ⟨fun ⟨_, hb, h⟩ => F.2.of_mk_le hb.le h, fun h => ⟨a, rfl, h⟩⟩
  right_inv G := Subtype.ext <| Set.ext fun x => by
    obtain ⟨a, rfl⟩ := FrameQuotient.mk_surjective x
    exact ⟨fun ⟨b, hb, h⟩ => hb ▸ h, fun h => ⟨a, rfl, h⟩⟩

end HofmannMislove

section Coherent

/-- Definition 12.2.6: coherent quantales. -/
class IsCoherentQuantale (A : Type u) [Monoid A] [CompleteLattice A] : Prop where
  sSup_compactsBelow : ∀ a : A, sSup (compactsBelow a) = a
  one_compact : IsCompactElement (1 : A)
  mul_compact : ∀ a b : A, IsCompactElement a → IsCompactElement b → IsCompactElement (a * b)

variable {A : Type u} [Monoid A] [CompleteLattice A] [IsQuantale A] [IsCoherentQuantale A]

omit [IsQuantale A] in
theorem IsCoherentQuantale.pow_compact {a : A} (ha : IsCompactElement a) (n : ℕ) :
    IsCompactElement (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_compact
  | succ n ih => rw [pow_succ]; exact mul_compact _ _ ih ha

/-- Theorem 12.2.7 (i). -/
theorem FrameQuotient.mk_le_mk_iff (h1 : (1 : A) = ⊤) {b c : A} (hb : IsCompactElement b) :
    mk b ≤ mk c ↔ ∃ r : ℕ, b ^ r ≤ c := by
  constructor
  · intro h
    have hle (a : A) : a ≤ 1 := h1 ▸ le_top
    have hF : IsQuantaleFilter fun a : A => ∃ r : ℕ, b ^ r ≤ a :=
      { one := ⟨0, by simp⟩
        mul_iff a a' := by
          constructor
          · rintro ⟨r, hr⟩
            exact ⟨⟨r, hr.trans (by simpa using quantale_mul_le_mul (le_refl a) (hle a'))⟩,
              ⟨r, hr.trans (by simpa using quantale_mul_le_mul (hle a) (le_refl a'))⟩⟩
          · rintro ⟨⟨r, hr⟩, s, hs⟩
            exact ⟨r + s, pow_add b r s ▸ quantale_mul_le_mul hr hs⟩
        sSup_iff S hS hd := by
          constructor
          · rintro ⟨r, hr⟩
            obtain ⟨a, ha, h⟩ := IsCoherentQuantale.pow_compact hb r S _ hS hd (isLUB_sSup S) hr
            exact ⟨a, ha, r, h⟩
          · rintro ⟨a, ha, r, hr⟩
            exact ⟨r, hr.trans (le_sSup ha)⟩ }
    exact hF.of_mk_le h ⟨1, by simp⟩
  · rintro ⟨r, hr⟩
    exact (le_mk_pow b r).trans (OrderHomClass.mono mk hr)

omit [Monoid A] [IsQuantale A] [IsCoherentQuantale A] in
theorem directedOn_compactsBelow_quantale (a : A) : DirectedOn (· ≤ ·) (compactsBelow a) :=
  fun x hx y hy => ⟨x ⊔ y, ⟨hx.1.sup hy.1, sup_le hx.2 hy.2⟩, le_sup_left, le_sup_right⟩

/-- Compact elements stay compact modulo frames. -/
theorem FrameQuotient.isCompactElement_mk (h1 : (1 : A) = ⊤) {b : A} (hb : IsCompactElement b) :
    IsCompactElement (mk b) := by
  intro S u hne hd hu hle
  obtain ⟨x, hx⟩ := hne
  let T : Set A := {c | mk c ∈ S}
  have hT : mk (sSup T) = u := by
    rw [map_sSup, ← hu.sSup_eq]
    exact congrArg sSup (Set.image_preimage_eq S mk_surjective)
  obtain ⟨r, hr⟩ := (mk_le_mk_iff h1 hb).1 (hle.trans hT.ge)
  obtain ⟨c, hc, h⟩ := IsCoherentQuantale.pow_compact hb r T _ (mk_surjective.nonempty_preimage.2
    ⟨x, hx⟩) (directedOn_preimage_mk hd) (isLUB_sSup T) hr
  exact ⟨_, hc, (mk_le_mk_iff h1 hb).2 ⟨r, h⟩⟩

/-- Theorem 12.2.7 (ii). -/
theorem FrameQuotient.isCompactElement_mk_iff (h1 : (1 : A) = ⊤) {a : A} :
    IsCompactElement (mk a) ↔ ∃ a', IsCompactElement a' ∧ mk a = mk a' := by
  constructor
  · intro h
    obtain ⟨_, ⟨a', ha', rfl⟩, hle⟩ := h (mk '' compactsBelow a) (mk a)
      (Set.Nonempty.image _ ⟨⊥, .bot, bot_le⟩)
      ((directedOn_compactsBelow_quantale a).image_of_monotone (OrderHomClass.mono mk))
      (by
        have := isLUB_sSup (mk '' compactsBelow a)
        rwa [← map_sSup, IsCoherentQuantale.sSup_compactsBelow] at this) le_rfl
    exact ⟨a', ha'.1, le_antisymm hle (OrderHomClass.mono mk ha'.2)⟩
  · rintro ⟨a', ha', h⟩
    rw [h]
    exact isCompactElement_mk h1 ha'

theorem isCoherentFrame_frameQuotient (h1 : (1 : A) = ⊤) : IsCoherentFrame (FrameQuotient A) where
  sSup_compactsBelow x := by
    refine le_antisymm (sSup_le fun k hk => hk.2) ?_
    obtain ⟨a, rfl⟩ := FrameQuotient.mk_surjective x
    conv_lhs => rw [← IsCoherentQuantale.sSup_compactsBelow a, map_sSup]
    refine sSup_le_sSup ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨FrameQuotient.isCompactElement_mk h1 hk.1, OrderHomClass.mono FrameQuotient.mk hk.2⟩
  top_compact := by
    rw [← FrameQuotient.mk_one]
    exact FrameQuotient.isCompactElement_mk h1 IsCoherentQuantale.one_compact
  inf_compact x y hx hy := by
    obtain ⟨a, rfl⟩ := FrameQuotient.mk_surjective x
    obtain ⟨b, rfl⟩ := FrameQuotient.mk_surjective y
    obtain ⟨a', ha', ha⟩ := (FrameQuotient.isCompactElement_mk_iff h1).1 hx
    obtain ⟨b', hb', hb⟩ := (FrameQuotient.isCompactElement_mk_iff h1).1 hy
    rw [ha, hb, ← FrameQuotient.mk_mul]
    exact FrameQuotient.isCompactElement_mk h1 (IsCoherentQuantale.mul_compact _ _ ha' hb')

/-- Theorem 12.2.7 (iii): the universal frame over a coherent quantale in which `1` is the greatest
element gives a spectral locale. -/
theorem TopSystem.isSpectral_quantaleSpectrum (h1 : (1 : A) = ⊤) :
    (quantaleSpectrum A).IsSpectral :=
  ⟨isLocalic_ofFrame _, isCoherentFrame_frameQuotient h1⟩

end Coherent

end TopologyViaLogic
