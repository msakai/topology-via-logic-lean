module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import TopologyViaLogic.Chapter5.Locale
public import TopologyViaLogic.Chapter5.Space

/-!
# Section 6.1: subsystems and embeddings

The book calls the subspace topology the *finest* one making the inclusion continuous. With its
own convention (finest means most open sets) this should read *coarsest*, which is what
`continuous_val_iff_le_subspace` states.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ w

namespace TopologyViaLogic.TopSystem

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

/-- The subsystem on a set of points, with the same opens. -/
def restrict (D : TopSystem.{u, v}) (Y : Set D.pt) : TopSystem.{u, v} := ⟨Y, D.Ω, fun y => D.sat y⟩

/-- The inclusion of a subsystem. -/
def restrictMap (D : TopSystem.{u, v}) (Y : Set D.pt) : Hom (D.restrict Y) D :=
  ⟨Subtype.val, FrameHom.id _, fun _ _ => Iff.rfl⟩

/-- A subsystem of a spatial system need not be spatial: the empty one is not, unless all opens
are equal. -/
theorem not_isSpatial_restrict_empty (D : TopSystem.{u, v}) [Nontrivial D.Ω] :
    ¬ (D.restrict ∅).IsSpatial := fun h =>
  bot_ne_top (α := D.Ω) (top_le_iff.1 (h.le_of_forall_sat (a := (⊤ : D.Ω)) fun x => x.2.elim))

/-- Definition 6.1.2. An embedding. -/
structure Hom.IsEmbedding (i : Hom D E) : Prop where
  pt_injective : Function.Injective i.pt
  Ω_surjective : Function.Surjective i.Ω

theorem isEmbedding_restrictMap (Y : Set D.pt) : (D.restrictMap Y).IsEmbedding :=
  ⟨Subtype.val_injective, Function.surjective_id⟩

/-- For a map out of a localic system, surjectivity on opens is enough. -/
theorem Hom.isEmbedding_iff_of_isLocalic (hD : D.IsLocalic) {i : Hom D E} :
    i.IsEmbedding ↔ Function.Surjective i.Ω := by
  refine ⟨fun h => h.2, fun h => ⟨fun y y' hy => ?_, h⟩⟩
  refine (isLocalic_iff_bijective.1 hD).1 (FrameHom.ext fun b => propext ?_)
  obtain ⟨a, rfl⟩ := h b
  rw [i.sat_iff, i.sat_iff, hy]

section Spaces

/-- Homeomorphic spaces give homeomorphic systems. -/
def Homeo.ofHomeomorph {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Homeo (ofSpace X) (ofSpace Y) where
  hom := (homSpaceEquiv X Y).symm ⟨h, h.continuous⟩
  inv := (homSpaceEquiv Y X).symm ⟨h.symm, h.symm.continuous⟩
  hom_inv := hom_ofSpace_ext (funext h.symm_apply_apply)
  inv_hom := hom_ofSpace_ext (funext h.apply_symm_apply)

variable {X : Type u} [TopologicalSpace X]

/-- Definition 6.1.1. The opens of a subspace are the sets `U ∩ Y`. -/
theorem isOpen_subspace_iff {Y : Set X} {V : Set Y} :
    IsOpen V ↔ ∃ U : Opens X, {y : Y | y.1 ∈ U} = V :=
  isOpen_induced_iff.trans ⟨fun ⟨U, hU, h⟩ => ⟨⟨U, hU⟩, h⟩, fun ⟨U, h⟩ => ⟨U, U.isOpen, h⟩⟩

/-- Definition 6.1.1. The subspace topology is the coarsest one making the inclusion
continuous. (In Mathlib `t ≤ t'` means that `t` is finer.) -/
theorem continuous_val_iff_le_subspace {Y : Set X} (t : TopologicalSpace Y) :
    @Continuous _ _ t _ (Subtype.val : Y → X) ↔ t ≤ instTopologicalSpaceSubtype :=
  continuous_iff_le_induced

/-- The subspace is the spatialization of the subsystem. -/
def spatRestrictHomeo (Y : Set X) :
    Homeo ((ofSpace X).restrict Y).spat (ofSpace Y) :=
  Homeo.ofHomeomorph (X := ((ofSpace X).restrict Y).pt) (Y := Y)
    { toFun := _root_.id
      invFun := _root_.id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ⟨fun _ hV => isOpen_subspace_iff.1 hV⟩
      continuous_invFun := ⟨fun _ hV => isOpen_subspace_iff.2 hV⟩ }

/-- Between spaces, Definition 6.1.2 is the usual notion of embedding. -/
theorem Hom.isEmbedding_iff_isEmbedding {Y : Type w} [TopologicalSpace Y]
    (i : Hom (ofSpace X) (ofSpace Y)) :
    i.IsEmbedding ↔ Topology.IsEmbedding (homSpaceEquiv X Y i) := by
  have key (V : Opens Y) : (show Opens X from i.Ω V : Set X) = homSpaceEquiv X Y i ⁻¹' V :=
    Set.ext fun x => i.sat_iff x V
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨le_antisymm (homSpaceEquiv X Y i).continuous.le_induced fun U hU => ?_⟩, h1⟩
    obtain ⟨V, hV⟩ := h2 (⟨U, hU⟩ : Opens X)
    exact ⟨(show Opens Y from V : Set Y), Opens.isOpen V,
      (key V).symm.trans (congrArg (fun W : Opens X => (W : Set X)) hV)⟩
  · intro h
    refine ⟨h.injective, fun U => ?_⟩
    obtain ⟨V, hV, e⟩ := h.isInducing.isOpen_iff.1 (Opens.isOpen U)
    exact ⟨(⟨V, hV⟩ : Opens Y), Opens.ext ((key ⟨V, hV⟩).trans e)⟩

end Spaces

end TopologyViaLogic.TopSystem
