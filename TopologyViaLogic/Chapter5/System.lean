module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Sections 5.1 and 5.2: topological systems and continuous maps

A topological system has a set of points, a frame of opens and a satisfaction relation
that respects finite meets and arbitrary joins. We store satisfaction as a frame
homomorphism `Ω → Prop` for each point (one of the equivalent forms listed in Section 5.6);
`TopSystem.ofRel` recovers the relational Definition 5.1.1.
-/

@[expose] public section

open Order

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace TopologyViaLogic

/-- Definition 5.1.1. A topological system `D = (pt D, ΩD)`. -/
structure TopSystem where
  /-- The points. -/
  pt : Type u
  /-- The opens. -/
  Ω : Type v
  [frame : Frame Ω]
  /-- `sat x a` means that the point `x` satisfies the open `a`. -/
  sat : pt → FrameHom Ω Prop

namespace TopSystem

attribute [instance] TopSystem.frame

section Sat

variable {D : TopSystem.{u, v}} {x : D.pt} {a b : D.Ω}

theorem sat_mono (h : a ≤ b) (ha : D.sat x a) : D.sat x b :=
  OrderHomClass.mono (D.sat x) h ha

@[simp] theorem sat_top : D.sat x ⊤ := by simp

@[simp] theorem not_sat_bot : ¬ D.sat x ⊥ := by simp

@[simp] theorem sat_inf : D.sat x (a ⊓ b) ↔ D.sat x a ∧ D.sat x b := by simp

theorem sat_finsetInf (S : Finset D.Ω) : D.sat x (S.inf id) ↔ ∀ a ∈ S, D.sat x a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S _ ih => rw [Finset.inf_insert, sat_inf, ih]; simp

theorem sat_inf_iff {G : Type*} {γ : G → D.Ω} {T : Finset G} :
    D.sat x (T.inf γ) ↔ ∀ g ∈ T, D.sat x (γ g) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact iff_of_true sat_top (by simp)
  | insert g T _ ih => rw [Finset.inf_insert, sat_inf, ih, Finset.forall_mem_insert]

theorem sat_sSup (S : Set D.Ω) : D.sat x (sSup S) ↔ ∃ a ∈ S, D.sat x a := by
  rw [map_sSup]; simp only [sSup_image, iSup_Prop_eq, exists_prop]

end Sat

/-- The relational form of Definition 5.1.1. -/
def ofRel (X : Type u) (A : Type v) [Frame A] (r : X → A → Prop)
    (hinf : ∀ x (S : Finset A), r x (S.inf id) ↔ ∀ a ∈ S, r x a)
    (hsup : ∀ x (S : Set A), r x (sSup S) ↔ ∃ a ∈ S, r x a) : TopSystem.{u, v} where
  pt := X
  Ω := A
  sat x :=
    { toFun := r x
      map_inf' := fun a b => by classical simpa using hinf x {a, b}
      map_top' := by simpa using hinf x ∅
      map_sSup' := fun S => by
        simp only [hsup, sSup_image, iSup_Prop_eq, exists_prop] }

/-- Definition 5.2.1. A continuous map `f : D → E`: a function on points and a frame
homomorphism on opens in the opposite direction, compatible with satisfaction. -/
@[ext] structure Hom (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) where
  /-- The points part. -/
  pt : D.pt → E.pt
  /-- The opens part. -/
  Ω : FrameHom E.Ω D.Ω
  sat_iff : ∀ x b, D.sat x (Ω b) ↔ E.sat (pt x) b

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}} {F : TopSystem.{u₂, v₂}}
  {G : TopSystem.{u₃, v₃}}

namespace Hom

/-- Definition 5.2.3. The identity map. -/
@[simps] def id (D : TopSystem.{u, v}) : Hom D D := ⟨_root_.id, FrameHom.id _, fun _ _ => Iff.rfl⟩

/-- Definition 5.2.3. Composition in diagrammatic order, the book's `f;g`. -/
@[simps] def andThen (f : Hom D E) (g : Hom E F) : Hom D F where
  pt := g.pt ∘ f.pt
  Ω := f.Ω.comp g.Ω
  sat_iff x b := (f.sat_iff x (g.Ω b)).trans (g.sat_iff (f.pt x) b)

@[inherit_doc] scoped[TopologyViaLogic] infixl:80 " ⨾ " => TopSystem.Hom.andThen

@[simp] theorem id_andThen (f : Hom D E) : id D ⨾ f = f := rfl

@[simp] theorem andThen_id (f : Hom D E) : f ⨾ id E = f := rfl

theorem andThen_assoc (f : Hom D E) (g : Hom E F) (h : Hom F G) :
    f ⨾ g ⨾ h = f ⨾ (g ⨾ h) := rfl

end Hom

/-- Definition 5.2.4. A homeomorphism, bundled with its inverse. -/
structure Homeo (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) where
  hom : Hom D E
  inv : Hom E D
  hom_inv : hom ⨾ inv = Hom.id D
  inv_hom : inv ⨾ hom = Hom.id E

namespace Homeo

/-- The identity homeomorphism. -/
def refl (D : TopSystem.{u, v}) : Homeo D D := ⟨Hom.id D, Hom.id D, rfl, rfl⟩

/-- The inverse homeomorphism. -/
def symm (h : Homeo D E) : Homeo E D := ⟨h.inv, h.hom, h.inv_hom, h.hom_inv⟩

/-- Composition of homeomorphisms. -/
def trans (h : Homeo D E) (k : Homeo E F) : Homeo D F where
  hom := h.hom ⨾ k.hom
  inv := k.inv ⨾ h.inv
  hom_inv := by
    rw [Hom.andThen_assoc, ← Hom.andThen_assoc k.hom, k.hom_inv, Hom.id_andThen, h.hom_inv]
  inv_hom := by
    rw [Hom.andThen_assoc, ← Hom.andThen_assoc h.inv, h.inv_hom, Hom.id_andThen, k.inv_hom]

@[simp] theorem inv_pt_hom_pt (h : Homeo D E) (x : D.pt) : h.inv.pt (h.hom.pt x) = x :=
  congrFun (congrArg Hom.pt h.hom_inv) x

@[simp] theorem hom_pt_inv_pt (h : Homeo D E) (y : E.pt) : h.hom.pt (h.inv.pt y) = y :=
  h.symm.inv_pt_hom_pt y

@[simp] theorem hom_Ω_inv_Ω (h : Homeo D E) (a : D.Ω) : h.hom.Ω (h.inv.Ω a) = a :=
  DFunLike.congr_fun (congrArg Hom.Ω h.hom_inv) a

@[simp] theorem inv_Ω_hom_Ω (h : Homeo D E) (b : E.Ω) : h.inv.Ω (h.hom.Ω b) = b :=
  h.symm.hom_Ω_inv_Ω b

/-- A continuous map that is bijective on points and on opens is a homeomorphism. -/
noncomputable def ofBijective (f : Hom D E) (hpt : f.pt.Bijective)
    (hΩ : Function.Bijective f.Ω) : Homeo D E :=
  let p := Equiv.ofBijective f.pt hpt
  let o := Equiv.ofBijective f.Ω hΩ
  have hp : ∀ y, f.pt (p.symm y) = y := p.apply_symm_apply
  have ho : ∀ a, f.Ω (o.symm a) = a := o.apply_symm_apply
  { hom := f
    inv :=
      { pt := p.symm
        Ω :=
          { toFun := o.symm
            map_inf' := fun a b => hΩ.1 (by rw [ho, map_inf f.Ω, ho, ho])
            map_top' := hΩ.1 (by rw [ho, map_top f.Ω])
            map_sSup' := fun S => hΩ.1 (by
              rw [ho, map_sSup f.Ω, Set.image_image]; simp only [ho, Set.image_id']) }
        sat_iff := fun y a => by
          change E.sat y (o.symm a) ↔ D.sat (p.symm y) a
          rw [← ho a, f.sat_iff, hp, ho] }
    hom_inv := Hom.ext (funext p.symm_apply_apply) (FrameHom.ext ho)
    inv_hom := Hom.ext (funext hp) (FrameHom.ext o.symm_apply_apply) }

/-- The frame part of a homeomorphism is an order isomorphism. -/
def orderIso (h : Homeo D E) : E.Ω ≃o D.Ω where
  toFun := h.hom.Ω
  invFun := h.inv.Ω
  left_inv := h.inv_Ω_hom_Ω
  right_inv := h.hom_Ω_inv_Ω
  map_rel_iff' {a b} := ⟨fun hab => by
    simpa using (OrderHomClass.mono h.inv.Ω hab : h.inv.Ω (h.hom.Ω a) ≤ h.inv.Ω (h.hom.Ω b)),
    fun hab => OrderHomClass.mono h.hom.Ω hab⟩

end Homeo

end TopSystem

end TopologyViaLogic
