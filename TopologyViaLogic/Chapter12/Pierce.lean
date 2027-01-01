module

public import Mathlib.RingTheory.Idempotents
public import TopologyViaLogic.Chapter9.StoneSpace

/-!
# Section 12.1: the Pierce spectrum

Rings are associative and unital, not necessarily commutative (Definition 12.0.1); this is
Mathlib's `Ring`. The central idempotents of a ring form a Boolean algebra (Proposition 12.1.1), so
their spectrum is a Stone locale, the Pierce spectrum.
-/

@[expose] public section

open TopologicalSpace

universe u v w

namespace TopologyViaLogic

/-- The set `E(R)` of central idempotents of a ring. -/
def CentralIdempotent (R : Type u) [Ring R] : Type u :=
  {e : R // e * e = e ∧ ∀ r, e * r = r * e}

namespace CentralIdempotent

variable {R : Type u} [Ring R]

@[ext] theorem ext {e f : CentralIdempotent R} (h : e.1 = f.1) : e = f := Subtype.ext h

theorem mul_self (e : CentralIdempotent R) : e.1 * e.1 = e.1 := e.2.1

theorem comm (e : CentralIdempotent R) (r : R) : e.1 * r = r * e.1 := e.2.2 r

theorem mul_self_mul (e : CentralIdempotent R) (r : R) : e.1 * (e.1 * r) = e.1 * r := by
  rw [← mul_assoc, e.mul_self]

/-- In a commutative ring every idempotent is central. -/
def ofComm {R : Type u} [CommRing R] (e : R) (he : e * e = e) : CentralIdempotent R :=
  ⟨e, he, fun r => mul_comm e r⟩

/-- `E(R)` is ordered by `e ≤ f` iff `ef = e`. -/
instance : PartialOrder (CentralIdempotent R) where
  le e f := e.1 * f.1 = e.1
  le_refl e := e.mul_self
  le_trans e f g (hef : _ = _) (hfg : _ = _) := by
    rw [← hef, mul_assoc, hfg]
  le_antisymm e f (hef : _ = _) (hfe : _ = _) := ext (by rw [← hef, e.comm, hfe])

theorem le_def {e f : CentralIdempotent R} : e ≤ f ↔ e.1 * f.1 = e.1 := Iff.rfl

/-- The meet of two central idempotents is their product. -/
instance : Min (CentralIdempotent R) where
  min e f := ⟨e.1 * f.1, by
    rw [mul_assoc, ← mul_assoc f.1, f.comm e.1, mul_assoc, f.mul_self, e.mul_self_mul],
    fun r => by rw [mul_assoc, f.comm, ← mul_assoc, e.comm, mul_assoc]⟩

/-- The join of two central idempotents is `e + f - ef`. -/
instance : Max (CentralIdempotent R) where
  max e f := ⟨e.1 + f.1 - e.1 * f.1, by
    have h : f.1 * e.1 = e.1 * f.1 := f.comm _
    have h' : f.1 * (e.1 * f.1) = e.1 * f.1 := by rw [← mul_assoc, h, mul_assoc, f.mul_self]
    simp only [mul_sub, sub_mul, mul_add, add_mul, e.mul_self, f.mul_self, h, h', mul_assoc,
      e.mul_self_mul]
    abel,
    fun r => by
      have : e.1 * f.1 * r = r * (e.1 * f.1) := (e ⊓ f).comm r
      rw [sub_mul, mul_sub, add_mul, mul_add, this, e.comm, f.comm]⟩

/-- The complement of a central idempotent is `1 - e`. -/
instance : Compl (CentralIdempotent R) where
  compl e := ⟨1 - e.1, by simp [mul_sub, sub_mul, e.mul_self],
    fun r => by simp [mul_sub, sub_mul, e.comm]⟩

instance : Top (CentralIdempotent R) := ⟨⟨1, by simp, by simp⟩⟩
instance : Bot (CentralIdempotent R) := ⟨⟨0, by simp, by simp⟩⟩

@[simp] theorem val_inf (e f : CentralIdempotent R) : (e ⊓ f).1 = e.1 * f.1 := rfl
@[simp] theorem val_sup (e f : CentralIdempotent R) : (e ⊔ f).1 = e.1 + f.1 - e.1 * f.1 := rfl
@[simp] theorem val_compl (e : CentralIdempotent R) : (eᶜ).1 = 1 - e.1 := rfl
@[simp] theorem val_top : (⊤ : CentralIdempotent R).1 = 1 := rfl
@[simp] theorem val_bot : (⊥ : CentralIdempotent R).1 = 0 := rfl

instance : Lattice (CentralIdempotent R) where
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  inf_le_left e f := by
    rw [le_def, val_inf, mul_assoc, f.comm, e.mul_self_mul]
  inf_le_right e f := by
    rw [le_def, val_inf, mul_assoc, f.mul_self]
  le_inf e f g (hf : _ = _) (hg : _ = _) := by
    rw [le_def, val_inf, ← mul_assoc, hf, hg]
  le_sup_left e f := by
    rw [le_def, val_sup, mul_sub, mul_add, e.mul_self, e.mul_self_mul, add_sub_cancel_right]
  le_sup_right e f := by
    rw [le_def, val_sup, mul_sub, mul_add, f.mul_self, ← mul_assoc, f.comm e.1, mul_assoc,
      f.mul_self, add_sub_cancel_left]
  sup_le e f g (he : _ = _) (hf : _ = _) := by
    rw [le_def, val_sup, sub_mul, add_mul, he, hf, mul_assoc, hf]

/-- Proposition 12.1.1. `E(R)` is a Boolean algebra whose meet is multiplication. -/
instance : BooleanAlgebra (CentralIdempotent R) where
  __ := DistribLattice.ofInfSupLe fun e f g => le_of_eq (ext (by
    change e.1 * (f.1 + g.1 - f.1 * g.1) = e.1 * f.1 + e.1 * g.1 - e.1 * f.1 * (e.1 * g.1)
    rw [mul_assoc e.1 f.1, ← mul_assoc f.1 e.1, f.comm e.1, mul_assoc e.1 f.1, e.mul_self_mul,
      mul_sub, mul_add]))
  le_top e := mul_one e.1
  bot_le e := zero_mul e.1
  inf_compl_le_bot e := le_of_eq (ext (by simp [mul_sub, e.mul_self]))
  top_le_sup_compl e := le_of_eq (ext (by simp [mul_sub, e.mul_self]))

theorem isIdempotentElem (e : CentralIdempotent R) : IsIdempotentElem e.1 := e.mul_self

theorem corner_mul (e : CentralIdempotent R) (r : R) : e.1 * r * e.1 = e.1 * r := by
  rw [mul_assoc, ← e.comm, e.mul_self_mul]

theorem eq_mul_of_mem_corner (e : CentralIdempotent R) (x : e.isIdempotentElem.Corner) :
    e.1 * x.1 = x.1 := by
  obtain ⟨_, r, rfl⟩ := x
  change e.1 * (e.1 * r * e.1) = e.1 * r * e.1
  rw [corner_mul, mul_self_mul]

theorem mul_compl (e : CentralIdempotent R) : e.1 * (eᶜ).1 = 0 := by simp [mul_sub, e.mul_self]

/-- A central idempotent `e` decomposes `R` as the direct product of the rings `eR` and
`(1 - e)R`. -/
def decomposition (e : CentralIdempotent R) :
    R ≃+* e.isIdempotentElem.Corner × eᶜ.isIdempotentElem.Corner where
  toFun r := (⟨e.1 * r * e.1, r, rfl⟩, ⟨(eᶜ).1 * r * (eᶜ).1, r, rfl⟩)
  invFun p := p.1.1 + p.2.1
  left_inv r := by
    change e.1 * r * e.1 + (eᶜ).1 * r * (eᶜ).1 = r
    rw [corner_mul, corner_mul, val_compl, ← add_mul, add_sub_cancel, one_mul]
  right_inv p := by
    have h1 := e.eq_mul_of_mem_corner p.1
    have h2 := eᶜ.eq_mul_of_mem_corner p.2
    have h3 : e.1 * p.2.1 = 0 := by rw [← h2, ← mul_assoc, mul_compl, zero_mul]
    have h4 : (eᶜ).1 * p.1.1 = 0 := by
      rw [← h1, ← mul_assoc, ← e.comm, mul_compl, zero_mul]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change e.1 * (p.1.1 + p.2.1) * e.1 = p.1.1
      rw [corner_mul, mul_add, h1, h3, add_zero]
    · change (eᶜ).1 * (p.1.1 + p.2.1) * (eᶜ).1 = p.2.1
      rw [corner_mul, mul_add, h2, h4, zero_add]
  map_mul' r s := by
    have key (f : CentralIdempotent R) :
        f.1 * (r * s) * f.1 = f.1 * r * f.1 * (f.1 * s * f.1) := by
      rw [corner_mul, corner_mul, corner_mul, mul_assoc f.1 r, ← mul_assoc r, ← f.comm r,
        mul_assoc f.1 r, f.mul_self_mul]
    exact Prod.ext (Subtype.ext (key e)) (Subtype.ext (key eᶜ))
  map_add' r s := by
    have key (f : CentralIdempotent R) :
        f.1 * (r + s) * f.1 = f.1 * r * f.1 + f.1 * s * f.1 := by rw [mul_add, add_mul]
    exact Prod.ext (Subtype.ext (key e)) (Subtype.ext (key eᶜ))

/-- A decomposition of `R` as a direct product gives a central idempotent. The
decomposition is recovered from it up to isomorphism; see `decomposition_ofDecomposition`. -/
def ofDecomposition {S : Type v} {T : Type w} [Ring S] [Ring T] (f : R ≃+* S × T) :
    CentralIdempotent R :=
  ⟨f.symm (1, 0), by rw [← map_mul]; simp, fun r => f.injective (by simp [Prod.ext_iff])⟩

/-- The idempotent of the decomposition given by `e` is `e` again. -/
theorem ofDecomposition_decomposition (e : CentralIdempotent R) :
    ofDecomposition e.decomposition = e := ext (add_zero e.1)

section Recover

variable {S : Type v} {T : Type w} [Ring S] [Ring T] (f : R ≃+* S × T)

theorem apply_ofDecomposition : f (ofDecomposition f).1 = (1, 0) := f.apply_symm_apply _

theorem apply_ofDecomposition_compl : f (ofDecomposition f)ᶜ.1 = (0, 1) := by
  rw [val_compl, map_sub, map_one, apply_ofDecomposition]
  simp [Prod.ext_iff]

/-- The first factor of a decomposition of `R` is `eR`, for the corresponding idempotent `e`. -/
def cornerEquivFst : (ofDecomposition f).isIdempotentElem.Corner ≃+* S where
  toFun x := (f x.1).1
  invFun s := ⟨f.symm (s, 0), f.symm (s, 0), f.injective (by simp [apply_ofDecomposition])⟩
  left_inv x := Subtype.ext <| f.injective <| by
    have h := congrArg f ((ofDecomposition f).eq_mul_of_mem_corner x)
    rw [map_mul, apply_ofDecomposition] at h
    simpa [Prod.ext_iff, eq_comm] using h
  right_inv s := by simp
  map_mul' x y := congrArg Prod.fst (map_mul f x.1 y.1)
  map_add' x y := congrArg Prod.fst (map_add f x.1 y.1)

/-- The second factor of a decomposition of `R` is `(1 - e)R`, for the corresponding idempotent
`e`. -/
def cornerEquivSnd : (ofDecomposition f)ᶜ.isIdempotentElem.Corner ≃+* T where
  toFun x := (f x.1).2
  invFun t := ⟨f.symm (0, t), f.symm (0, t), f.injective <| by
    simp [apply_ofDecomposition, Prod.ext_iff]⟩
  left_inv x := Subtype.ext <| f.injective <| by
    have h := congrArg f ((ofDecomposition f)ᶜ.eq_mul_of_mem_corner x)
    rw [map_mul, apply_ofDecomposition_compl] at h
    simpa [Prod.ext_iff, eq_comm] using h
  right_inv t := by simp
  map_mul' x y := congrArg Prod.snd (map_mul f x.1 y.1)
  map_add' x y := congrArg Prod.snd (map_add f x.1 y.1)

/-- A decomposition of `R` as a direct product is recovered from its central idempotent, up to
isomorphisms of the two factors. -/
theorem decomposition_ofDecomposition :
    (ofDecomposition f).decomposition.trans
      ((cornerEquivFst f).prodCongr (cornerEquivSnd f)) = f :=
  RingEquiv.ext fun r => by
    refine Prod.ext ?_ ?_
    · change (f ((ofDecomposition f).1 * r * (ofDecomposition f).1)).1 = (f r).1
      simp [apply_ofDecomposition]
    · change (f ((ofDecomposition f)ᶜ.1 * r * (ofDecomposition f)ᶜ.1)).2 = (f r).2
      simp [apply_ofDecomposition]

end Recover

end CentralIdempotent

namespace TopSystem

/-- The Pierce spectrum of a ring. -/
def pierceSpectrum (R : Type u) [Ring R] : TopSystem.{u, u} := spectrum (CentralIdempotent R)

/-- The Pierce spectrum is a Stone locale. -/
theorem isStone_pierceSpectrum (R : Type u) [Ring R] : (pierceSpectrum R).IsStone :=
  isStone_spectrum (CentralIdempotent R)

/-- The central idempotents are the clopen sets of the Pierce spectrum. -/
noncomputable def pierceClopensIso (R : Type u) [Ring R] :
    CentralIdempotent R ≃o Clopens (pierceSpectrum R).pt := clopensIso (CentralIdempotent R)

end TopSystem

end TopologyViaLogic
