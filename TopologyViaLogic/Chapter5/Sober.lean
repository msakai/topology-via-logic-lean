module

public import Mathlib.Topology.Sober
public import TopologyViaLogic.Chapter5.Space
public import TopologyViaLogic.Chapter5.Locale

/-!
# Section 5.5: spatial locales and sober spaces
-/

@[expose] public section

open Order TopologicalSpace

universe u v

namespace TopologyViaLogic

section Sober

variable {X : Type u} [TopologicalSpace X]

/-- Definition 5.5.1, first part: a closed set is irreducible iff its complement is a prime
open. Mathlib's `IsIrreducible` is used for the left-hand side. -/
theorem isIrreducible_compl_iff (U : Opens X) :
    IsIrreducible (U : Set X)ᶜ ↔ IsPrimeElem U := by
  have key : ∀ V : Opens X, ((U : Set X)ᶜ ∩ V).Nonempty ↔ ¬ V ≤ U := fun V => by
    rw [← SetLike.coe_subset_coe, Set.not_subset]
    exact ⟨fun ⟨x, h, h'⟩ => ⟨x, h', h⟩, fun ⟨x, h, h'⟩ => ⟨x, h', h⟩⟩
  rw [isPrimeElem_iff]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨?_, fun V W hVW => ?_⟩
    · rintro rfl
      simp at hne
    · by_contra! hc
      have := h V W V.isOpen W.isOpen ((key V).2 hc.1) ((key W).2 hc.2)
      exact (key (V ⊓ W)).1 (by simpa using this) hVW
  · rintro ⟨hne, h⟩
    refine ⟨?_, fun V W hV hW h1 h2 => ?_⟩
    · rw [Set.nonempty_compl]
      exact fun hU => hne (Opens.ext hU)
    · have h1' := (key ⟨V, hV⟩).1 h1
      have h2' := (key ⟨W, hW⟩).1 h2
      exact (key (⟨V, hV⟩ ⊓ ⟨W, hW⟩)).2 fun hle => (h _ _ hle).elim h1' h2'

/-- Definition 5.5.1. Every irreducible closed set has a unique generic point. -/
def IsSober (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsIrreducible F → IsClosed F → ∃! x, IsGenericPoint x F

/-- The book's sobriety is Mathlib's `QuasiSober` together with `T0Space`. -/
theorem isSober_iff : IsSober X ↔ QuasiSober X ∧ T0Space X := by
  constructor
  · refine fun h => ⟨⟨fun hF hc => (h _ hF hc).exists⟩, ⟨fun x y hxy => ?_⟩⟩
    exact (h _ isIrreducible_singleton.closure isClosed_closure).unique
      (inseparable_iff_closure_eq.1 hxy) rfl
  · rintro ⟨_, _⟩ F hF hc
    obtain ⟨x, hx⟩ := QuasiSober.sober hF hc
    exact ⟨x, hx, fun y hy => (inseparable_iff_closure_eq.2 (hy.trans hx.symm)).eq⟩

/-- The discussion before Definition 5.5.1: `x` is generic for the complement of `U` iff `x`
is the point corresponding to `U`. -/
theorem isGenericPoint_compl_iff (x : X) (U : Opens X) :
    IsGenericPoint x (U : Set X)ᶜ ↔ ∀ V : Opens X, x ∈ V ↔ ¬ V ≤ U := by
  constructor
  · intro h V
    rw [← SetLike.mem_coe, h.mem_open_set_iff V.isOpen, ← SetLike.coe_subset_coe, Set.not_subset]
    exact ⟨fun ⟨x, h, h'⟩ => ⟨x, h', h⟩, fun ⟨x, h, h'⟩ => ⟨x, h', h⟩⟩
  · intro h
    apply subset_antisymm
    · refine closure_minimal ?_ U.isOpen.isClosed_compl
      rw [Set.singleton_subset_iff]
      exact fun hx => (h U).1 hx le_rfl
    · have := not_not.1 (mt (h ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩).2
        fun hx => hx (subset_closure rfl))
      exact Set.compl_subset_comm.1 this

/-- A topological space is localic iff it is sober. -/
theorem isLocalic_ofSpace_iff : (TopSystem.ofSpace X).IsLocalic ↔ IsSober X := by
  have key : ∀ (x : X) (U : Opens X) (hU : IsPrimeElem U),
      (TopSystem.ofSpace X).sat x = pointOfPrime U hU ↔ IsGenericPoint x (U : Set X)ᶜ := by
    intro x U hU
    rw [isGenericPoint_compl_iff]
    exact (DFunLike.ext_iff (F := FrameHom (Opens X) Prop)).trans
      (forall_congr' fun V => eq_iff_iff)
  rw [TopSystem.isLocalic_iff_bijective, Function.bijective_iff_existsUnique]
  constructor
  · intro h F hF hc
    obtain ⟨U, rfl⟩ : ∃ U : Opens X, (U : Set X)ᶜ = F := ⟨⟨Fᶜ, hc.isOpen_compl⟩, compl_compl F⟩
    have hU := (isIrreducible_compl_iff U).1 hF
    exact (existsUnique_congr fun x => key x U hU).1 (h (pointOfPrime U hU))
  · intro h φ
    obtain ⟨⟨U, hU⟩, rfl⟩ := pointEquivPrime.symm.surjective φ
    exact (existsUnique_congr fun x => key x U hU).2
      (h _ ((isIrreducible_compl_iff U).2 hU) U.isOpen.isClosed_compl)

/-- Proposition 5.5.3. Hausdorff spaces (Definition 5.5.2, Mathlib's `T2Space`) are sober. -/
theorem isSober_of_t2 [T2Space X] : IsSober X := isSober_iff.2 ⟨inferInstance, inferInstance⟩

end Sober

namespace TopSystem

/-- Proposition 5.5.4 (i). The localification of a space is spatial. -/
theorem isSpatial_loc_ofSpace (X : Type u) [TopologicalSpace X] :
    (ofSpace X).loc.IsSpatial := by
  refine ((isSpatial_tfae _).out 1 2 :) |>.2 fun a b h => ?_
  exact Opens.ext (Set.ext fun x => h ((ofSpace X).sat x))

/-- Proposition 5.5.4 (ii). The spatialization of a localic system is localic. -/
theorem IsLocalic.spat {D : TopSystem.{u, v}} (h : D.IsLocalic) : D.spat.IsLocalic := by
  rw [isLocalic_iff_bijective] at h ⊢
  constructor
  · intro x y hxy
    refine h.1 (FrameHom.ext fun a => propext ?_)
    exact (D.spatMap.sat_iff x a).symm.trans ((by rw [hxy]) : _ ↔ _) |>.trans
      (D.spatMap.sat_iff y a)
  · intro φ
    obtain ⟨x, hx⟩ := h.2 (φ.comp D.spatMap.Ω)
    refine ⟨x, FrameHom.ext fun U => propext ?_⟩
    obtain ⟨a, rfl⟩ := D.spatMap_Ω_surjective U
    refine (D.spatMap.sat_iff x a).trans ?_
    change D.sat x a ↔ _
    rw [hx]
    rfl

end TopSystem

end TopologyViaLogic
