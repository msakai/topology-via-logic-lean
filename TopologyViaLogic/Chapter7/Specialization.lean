module

public import Mathlib.Topology.Separation.Basic
public import TopologyViaLogic.Chapter5.Space

/-!
# Section 7.1: the specialization preorder

Only the part needed for Chapter 8 is formalized here.
-/

@[expose] public section

universe u v

namespace TopologyViaLogic.TopSystem

/-- Definition 7.1.1. `D.Spec x y` is the book's `x ⊑ y`: `y` satisfies every open that `x`
satisfies. -/
def Spec (D : TopSystem.{u, v}) (x y : D.pt) : Prop := ∀ a, D.sat x a → D.sat y a

variable {D : TopSystem.{u, v}}

theorem Spec.refl (x : D.pt) : D.Spec x x := fun _ => id

theorem Spec.trans {x y z : D.pt} (h : D.Spec x y) (h' : D.Spec y z) : D.Spec x z :=
  fun a ha => h' a (h a ha)

/-- Mathlib's `y ⤳ x` runs in the opposite direction to the book's `x ⊑ y`. -/
theorem spec_iff_specializes {x y : D.pt} : D.Spec x y ↔ y ⤳ x := by
  rw [specializes_iff_forall_open]
  constructor
  · rintro h _ ⟨a, rfl⟩ hx
    exact h a hx
  · exact fun h a hx => h _ (isOpen_extent a) hx

/-- Definition 7.1.4. A system is `T₀` iff `⊑` is antisymmetric; this is Mathlib's `T0Space`
for the topology of extents. -/
theorem t0Space_iff : T0Space D.pt ↔ ∀ x y : D.pt, D.Spec x y → D.Spec y x → x = y := by
  simp only [spec_iff_specializes]
  constructor
  · exact fun _ x y h h' => (h'.antisymm h).eq
  · exact fun H => ⟨fun x y h => H x y h.symm.specializes h.specializes⟩

end TopologyViaLogic.TopSystem
