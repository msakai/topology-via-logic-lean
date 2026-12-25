module

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Separation.Hausdorff
public import TopologyViaLogic.Chapter5.Kahn
public import TopologyViaLogic.Chapter5.Locale
public import TopologyViaLogic.Chapter5.Space

/-!
# Section 7.1: the specialization preorder
-/

@[expose] public section

open Order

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

/-- For a space, `⊑` is the opposite of Mathlib's specialization for its own topology. -/
theorem spec_ofSpace_iff {X : Type u} [TopologicalSpace X] {x y : X} :
    (ofSpace X).Spec x y ↔ y ⤳ x := by
  rw [specializes_iff_forall_open]
  exact ⟨fun h U hU hx => h (⟨U, hU⟩ : TopologicalSpace.Opens X) hx,
    fun h U hx => h _ (TopologicalSpace.Opens.isOpen U) hx⟩

/-- Example 7.1.2. In the Kahn domain, `⊑` is the prefix ordering. -/
theorem spec_kahn_iff {X : Type u} {s t : KSeq X} : (kahn X).Spec s t ↔ s ≤ t := by
  rw [KSeq.le_iff]
  constructor
  · exact fun h l hl => kahn_sat_starts.1 (h _ (kahn_sat_starts.2 hl))
  · exact fun h a ⟨l, hl, hs⟩ => ⟨l, hl, h l hs⟩

/-- In the Alexandrov topology of a preorder, `⊑` is the given preorder. -/
theorem spec_upperSet_iff {X : Type u} [Preorder X] {x y : X} :
    (@ofSpace X (Topology.upperSet X)).Spec x y ↔ x ≤ y := by
  let _ : TopologicalSpace X := Topology.upperSet X
  constructor
  · exact fun h => h (⟨Set.Ici x, IsUpperSet.Ici x⟩ : TopologicalSpace.Opens X) (le_refl x)
  · exact fun h U hx => (TopologicalSpace.Opens.isOpen U : IsUpperSet _) h hx

/-- Definition 7.1.4. A system is `T₀` iff `⊑` is antisymmetric; this is Mathlib's `T0Space`
for the topology of extents. -/
theorem t0Space_iff : T0Space D.pt ↔ ∀ x y : D.pt, D.Spec x y → D.Spec y x → x = y := by
  simp only [spec_iff_specializes]
  constructor
  · exact fun _ x y h h' => (h'.antisymm h).eq
  · exact fun H => ⟨fun x y h => H x y h.symm.specializes h.specializes⟩

/-- A system is `T₁` iff `⊑` is discrete; this is Mathlib's `T1Space` for the topology of
extents. -/
theorem t1Space_iff : T1Space D.pt ↔ ∀ x y : D.pt, D.Spec x y ↔ x = y := by
  simp only [spec_iff_specializes]
  constructor
  · exact fun _ x y => specializes_iff_eq.trans eq_comm
  · exact fun H => t1Space_iff_specializes_imp_eq.2 fun x y h => ((H y x).1 h).symm

/-- Proposition 7.1.3. In a Hausdorff space the specialization ordering is discrete. -/
theorem spec_iff_eq_of_t2 {X : Type u} [TopologicalSpace X] [T2Space X] {x y : X} :
    (ofSpace X).Spec x y ↔ x = y :=
  spec_ofSpace_iff.trans (specializes_iff_eq.trans eq_comm)

/-- In an indiscrete space all points are related, so it is not `T₀` if it has two points. -/
theorem spec_indiscrete {X : Type u} (x y : X) : (@ofSpace X ⊤).Spec x y := by
  let _ : TopologicalSpace X := ⊤
  refine spec_ofSpace_iff.2 (specializes_iff_forall_open.2 fun U hU hx => ?_)
  rcases TopologicalSpace.isOpen_top_iff U |>.1 hU with rfl | rfl
  exacts [hx.elim, trivial]

/-- Localic systems are `T₀`. -/
theorem IsLocalic.t0Space (h : D.IsLocalic) : T0Space D.pt :=
  t0Space_iff.2 fun _ _ hxy hyx => (isLocalic_iff_bijective.1 h).1 <|
    FrameHom.ext fun a => propext ⟨hxy a, hyx a⟩

/-- The equivalence relation of the `T₀`-ification. -/
def specSetoid (D : TopSystem.{u, v}) : Setoid D.pt where
  r x y := D.Spec x y ∧ D.Spec y x
  iseqv := ⟨fun x => ⟨.refl x, .refl x⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

/-- The `T₀`-ification of a system. -/
def t0ify (D : TopSystem.{u, v}) : TopSystem.{u, v} where
  pt := Quotient D.specSetoid
  Ω := D.Ω
  sat := Quotient.lift D.sat fun _ _ h => FrameHom.ext fun a => propext ⟨h.1 a, h.2 a⟩

/-- The quotient map to the `T₀`-ification. -/
def t0ifyMap (D : TopSystem.{u, v}) : Hom D D.t0ify where
  pt x := Quotient.mk D.specSetoid x
  Ω := FrameHom.id _
  sat_iff _ _ := Iff.rfl

theorem t0Space_t0ify (D : TopSystem.{u, v}) : T0Space D.t0ify.pt :=
  t0Space_iff.2 <| by
    rintro ⟨x⟩ ⟨y⟩ h h'
    exact Quotient.sound (s := D.specSetoid) ⟨h, h'⟩

end TopologyViaLogic.TopSystem
