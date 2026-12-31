module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopologyViaLogic.Chapter6.Subsystem

/-!
# Chapter 6, Exercise 8: the Euclidean plane

The introduction of the book explains open sets of the plane by means of boundary points: `x` is a
boundary point of a set if, however closely one looks at it, there are points near `x` inside the
set and points outside. An open set is one that contains none of its boundary points. We make this
precise with the Euclidean distance, and show that the resulting space is homeomorphic to `ℝ × ℝ`.
-/

@[expose] public section

namespace TopologyViaLogic

/-- The plane of Euclidean geometry: pairs of real numbers with the distance
`√((x₀ - y₀)² + (x₁ - y₁)²)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

theorem Plane.dist_eq (x y : Plane) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- A boundary point of a set `S` in the plane, as described in Chapter 1. -/
def IsBoundaryPoint (S : Set Plane) (x : Plane) : Prop :=
  ∀ ε > 0, (∃ y ∈ S, dist y x < ε) ∧ ∃ y ∉ S, dist y x < ε

/-- An open set, as described in Chapter 1: it contains none of its boundary points. -/
def IsPlaneOpen (S : Set Plane) : Prop := ∀ x, IsBoundaryPoint S x → x ∉ S

/-- Around every point of an open set there is a disc contained in the set. -/
theorem isPlaneOpen_iff {S : Set Plane} :
    IsPlaneOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, dist y x < ε → y ∈ S := by
  refine forall_congr' fun x => ⟨fun h hx => ?_, fun h hb hx => ?_⟩
  · by_contra! H
    refine h (fun ε hε => ⟨⟨x, hx, by rwa [dist_self]⟩, ?_⟩) hx
    obtain ⟨y, hy, hyS⟩ := H ε hε
    exact ⟨y, hyS, hy⟩
  · obtain ⟨ε, hε, h⟩ := h hx
    obtain ⟨y, hyS, hy⟩ := (hb ε hε).2
    exact hyS (h y hy)

/-- The topology on the plane whose open sets are those of Chapter 1. -/
@[instance_reducible] def planeTopology : TopologicalSpace Plane where
  IsOpen := IsPlaneOpen
  isOpen_univ := isPlaneOpen_iff.2 fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩
  isOpen_inter S T hS hT := isPlaneOpen_iff.2 fun x hx => by
    obtain ⟨ε, hε, h⟩ := isPlaneOpen_iff.1 hS x hx.1
    obtain ⟨δ, hδ, h'⟩ := isPlaneOpen_iff.1 hT x hx.2
    exact ⟨min ε δ, lt_min hε hδ, fun y hy =>
      ⟨h y (hy.trans_le (min_le_left _ _)), h' y (hy.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion 𝒮 h𝒮 := isPlaneOpen_iff.2 fun x ⟨S, hS, hx⟩ => by
    obtain ⟨ε, hε, h⟩ := isPlaneOpen_iff.1 (h𝒮 S hS) x hx
    exact ⟨ε, hε, fun y hy => ⟨S, hS, h y hy⟩⟩

/-- This is the topology that Mathlib puts on the plane. -/
theorem planeTopology_eq : planeTopology = (inferInstance : TopologicalSpace Plane) :=
  TopologicalSpace.ext (funext fun _ => propext (isPlaneOpen_iff.trans Metric.isOpen_iff.symm))

/-- The two coordinates of a point in the plane. -/
noncomputable def planeCoordinates : Plane ≃ₜ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow

/-- Exercise 8. The plane, with the open sets of Chapter 1, is homeomorphic to the product space
`ℝ × ℝ`. -/
noncomputable def planeHomeo :
    TopSystem.Homeo (@TopSystem.ofSpace Plane planeTopology) (TopSystem.ofSpace (ℝ × ℝ)) :=
  (TopSystem.homeoOfTopologyEq planeTopology_eq).trans (.ofHomeomorph planeCoordinates)

/-- The homeomorphism takes a point to its coordinates. -/
theorem planeCoordinates_apply (x : Plane) : planeCoordinates x = (x 0, x 1) := rfl

end TopologyViaLogic
