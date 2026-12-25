module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.ContinuousMap.Basic
public import TopologyViaLogic.Chapter5.System

/-!
# Section 5.3: topological spaces as topological systems, and spatialization

Theorem 5.3.2 (continuity on the real line as "no jumps") is informal in the book and is not
formalized.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ w

namespace TopologyViaLogic.TopSystem

/-- Example 5.1.6. A topological space as a topological system. -/
def ofSpace (X : Type u) [TopologicalSpace X] : TopSystem.{u, u} where
  pt := X
  Ω := Opens X
  sat x :=
    { toFun := fun U => x ∈ U
      map_inf' := fun _ _ => rfl
      map_top' := by simp
      map_sSup' := fun s => by simp [sSup_image] }

@[simp] theorem ofSpace_sat {X : Type u} [TopologicalSpace X] (x : X) (U : Opens X) :
    (ofSpace X).sat x U ↔ x ∈ U := Iff.rfl

section Maps

variable {X : Type u} [TopologicalSpace X] {E : TopSystem.{u₁, v₁}}

/-- A map out of a space is determined by its points part. -/
theorem hom_ofSpace_ext {f g : Hom (ofSpace X) E} (h : f.pt = g.pt) : f = g := by
  refine Hom.ext h (FrameHom.ext fun b => Opens.ext (Set.ext fun x => ?_))
  exact (f.sat_iff x b).trans ((by rw [h]) : _ ↔ _) |>.trans (g.sat_iff x b).symm

/-- Inverse image along a function whose inverse images of opens are open. -/
def preimageHom (f : X → E.pt) (hf : ∀ b, IsOpen {x | E.sat (f x) b}) :
    FrameHom E.Ω (Opens X) where
  toFun b := ⟨{x | E.sat (f x) b}, hf b⟩
  map_inf' _ _ := Opens.ext (Set.ext fun _ => sat_inf)
  map_top' := Opens.ext (Set.ext fun _ => iff_of_true sat_top trivial)
  map_sSup' S := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Opens.mem_sSup]
    refine (sat_sSup S).trans ⟨?_, ?_⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨_, ⟨a, ha, rfl⟩, hx⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ha, hx⟩

/-- The remark after Proposition 5.3.1: for maps out of a space into any system it suffices
that inverse images of opens are open. -/
def homOfIsOpen (f : X → E.pt) (hf : ∀ b, IsOpen {x | E.sat (f x) b}) :
    Hom (ofSpace X) E where
  pt := f
  Ω := preimageHom f hf
  sat_iff _ _ := Iff.rfl

theorem isOpen_preimage_sat (f : Hom (ofSpace X) E) (b : E.Ω) :
    IsOpen {x : X | E.sat (f.pt x) b} := by
  let W : Opens X := f.Ω b
  have h : {x : X | E.sat (f.pt x) b} = (W : Set X) := by
    ext x; exact (f.sat_iff x b).symm
  exact h ▸ W.isOpen

/-- Proposition 5.3.1. Between spaces, continuous maps of systems are continuous functions. -/
def homSpaceEquiv (X : Type u) (Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    Hom (ofSpace X) (ofSpace Y) ≃ C(X, Y) where
  toFun f := ⟨f.pt, ⟨fun V hV => isOpen_preimage_sat f (⟨V, hV⟩ : Opens Y)⟩⟩
  invFun f := homOfIsOpen (E := ofSpace Y) f fun V => V.isOpen.preimage f.continuous
  left_inv _ := hom_ofSpace_ext rfl
  right_inv _ := rfl

end Maps

/-- Definition 5.3.3. The extent of an open. -/
def extent (D : TopSystem.{u, v}) (a : D.Ω) : Set D.pt := {x | D.sat x a}

@[simp] theorem mem_extent {D : TopSystem.{u, v}} {a : D.Ω} {x : D.pt} :
    x ∈ D.extent a ↔ D.sat x a := Iff.rfl

/-- Theorem 5.3.4 (i). The extents form a topology on the points. -/
instance instTopologicalSpacePt (D : TopSystem.{u, v}) : TopologicalSpace D.pt where
  IsOpen U := ∃ a, D.extent a = U
  isOpen_univ := ⟨⊤, Set.ext fun _ => iff_of_true sat_top trivial⟩
  isOpen_inter := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ⊓ b, Set.ext fun _ => sat_inf⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨sSup {a | D.extent a ∈ S}, Set.ext fun x => ?_⟩
    rw [mem_extent, sat_sSup]
    constructor
    · rintro ⟨a, ha, hx⟩
      exact ⟨_, ha, hx⟩
    · rintro ⟨U, hU, hx⟩
      obtain ⟨a, rfl⟩ := hS U hU
      exact ⟨a, hU, hx⟩

variable {D : TopSystem.{u, v}}

theorem isOpen_pt_iff {U : Set D.pt} : IsOpen U ↔ ∃ a, D.extent a = U := Iff.rfl

theorem isOpen_extent (a : D.Ω) : IsOpen (D.extent a) := ⟨a, rfl⟩

/-- The topology of Theorem 5.3.4 gives back the original one for a space. -/
theorem isOpen_ofSpace_pt_iff {X : Type u} [TopologicalSpace X] {U : Set X} :
    IsOpen (X := (ofSpace X).pt) U ↔ IsOpen U :=
  ⟨by rintro ⟨V, rfl⟩; exact Opens.isOpen V, fun h => ⟨(⟨U, h⟩ : Opens X), rfl⟩⟩

/-- Theorem 5.3.4 (i). The spatialization of a system. -/
def spat (D : TopSystem.{u, v}) : TopSystem.{u, u} := ofSpace D.pt

/-- Theorem 5.3.4 (ii). The natural map `e : Spat D → D`. -/
def spatMap (D : TopSystem.{u, v}) : Hom D.spat D := homOfIsOpen _root_.id isOpen_extent

theorem spatMap_Ω_surjective (D : TopSystem.{u, v}) : Function.Surjective D.spatMap.Ω := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

/-- Theorem 5.3.4 (iii). Maps from a space into `D` factor uniquely through `Spat D`. -/
theorem existsUnique_spat_factor {X : Type w} [TopologicalSpace X] (f : Hom (ofSpace X) D) :
    ∃! g : Hom (ofSpace X) D.spat, g ⨾ D.spatMap = f := by
  refine ⟨homOfIsOpen (E := D.spat) f.pt ?_, hom_ofSpace_ext rfl, ?_⟩
  · rintro ⟨_, a, rfl⟩
    exact isOpen_preimage_sat f a
  · rintro g rfl
    exact hom_ofSpace_ext rfl

/-- A system is spatial if it is homeomorphic to a topological space. -/
def IsSpatial (D : TopSystem.{u, v}) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (Homeo D (ofSpace X))

theorem isSpatial_ofSpace (X : Type u) [TopologicalSpace X] : (ofSpace X).IsSpatial :=
  ⟨X, _, ⟨Homeo.refl _⟩⟩

theorem isSpatial_spat (D : TopSystem.{u, v}) : D.spat.IsSpatial := isSpatial_ofSpace _

/-- Proposition 5.3.5. Characterizations of spatiality. -/
theorem isSpatial_tfae (D : TopSystem.{u, v}) : List.TFAE
    [D.IsSpatial,
     ∀ a b : D.Ω, (∀ x, D.sat x a ↔ D.sat x b) → a = b,
     ∀ a b : D.Ω, (∀ x, D.sat x a → D.sat x b) → a ≤ b] := by
  tfae_have 1 → 2 := by
    rintro ⟨X, _, ⟨h⟩⟩ a b hab
    have key : h.inv.Ω a = h.inv.Ω b := Opens.ext (Set.ext fun x =>
      (h.inv.sat_iff x a).trans ((hab _).trans (h.inv.sat_iff x b).symm))
    rw [← h.hom_Ω_inv_Ω a, key, h.hom_Ω_inv_Ω]
  tfae_have 2 → 3 := fun H a b hab =>
    inf_eq_left.1 (H _ _ fun x => sat_inf.trans (and_iff_left_of_imp (hab x)))
  tfae_have 3 → 1 := fun H => by
    have inj : Function.Injective D.spatMap.Ω := fun a b hab => by
      have h : ∀ x, D.sat x a ↔ D.sat x b := fun x =>
        Set.ext_iff.1 (congrArg (fun U : Opens D.pt => (U : Set D.pt)) hab) x
      exact le_antisymm (H _ _ fun x => (h x).1) (H _ _ fun x => (h x).2)
    exact ⟨D.pt, _, ⟨(Homeo.ofBijective D.spatMap Function.bijective_id
      ⟨inj, D.spatMap_Ω_surjective⟩).symm⟩⟩
  tfae_finish

theorem IsSpatial.le_of_forall_sat (h : D.IsSpatial) {a b : D.Ω}
    (hab : ∀ x, D.sat x a → D.sat x b) : a ≤ b :=
  ((isSpatial_tfae D).out 1 3 :) |>.1 h a b hab

theorem IsSpatial.ext (hD : D.IsSpatial) {a b : D.Ω} (h : ∀ x, D.sat x a ↔ D.sat x b) : a = b :=
  le_antisymm (hD.le_of_forall_sat fun x => (h x).1) (hD.le_of_forall_sat fun x => (h x).2)

theorem IsSpatial.exists_sat (hD : D.IsSpatial) {a : D.Ω} (ha : a ≠ ⊥) : ∃ x, D.sat x a := by
  by_contra! h
  exact ha (le_bot_iff.1 (hD.le_of_forall_sat fun x hx => (h x hx).elim))

/-- For maps out of a spatial system, a function on opens that is compatible with satisfaction
is automatically a frame homomorphism. -/
def homOfSpatial {E : TopSystem.{u₁, v₁}} (hD : D.IsSpatial) (f : D.pt → E.pt)
    (φ : E.Ω → D.Ω) (h : ∀ x b, D.sat x (φ b) ↔ E.sat (f x) b) : Hom D E where
  pt := f
  Ω :=
    { toFun := φ
      map_top' := hD.ext fun x => (h x ⊤).trans (iff_of_true sat_top sat_top)
      map_inf' := fun b c => hD.ext fun x => by rw [h, sat_inf, sat_inf, h, h]
      map_sSup' := fun S => hD.ext fun x => by
        rw [h, sat_sSup, sat_sSup, Set.exists_mem_image]
        simp only [h] }
  sat_iff := h

/-- For maps out of a spatial system, the points part determines the map. -/
theorem IsSpatial.hom_ext {E : TopSystem.{u₁, v₁}} (hD : D.IsSpatial)
    {f g : Hom D E} (h : ∀ x, f.pt x = g.pt x) : f = g :=
  Hom.ext (funext h) (DFunLike.ext _ _ fun b => hD.ext fun x => by
    rw [f.sat_iff, g.sat_iff, h])

/-- A spatial system is its own spatialization. -/
noncomputable def IsSpatial.homeoSpat (hD : D.IsSpatial) : Homeo D D.spat :=
  (Homeo.ofBijective D.spatMap Function.bijective_id
    ⟨fun _ _ hab => hD.ext fun x =>
      Iff.of_eq (congrArg (fun U : D.spat.Ω => D.spat.sat x U) hab),
      D.spatMap_Ω_surjective⟩).symm

/-- Equal topologies give homeomorphic systems. -/
def homeoOfTopologyEq {X : Type u} {t t' : TopologicalSpace X} (h : t = t') :
    Homeo (@ofSpace X t) (@ofSpace X t') := by
  subst h
  exact .refl _

end TopologyViaLogic.TopSystem
