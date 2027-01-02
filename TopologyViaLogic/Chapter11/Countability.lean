module

public import TopologyViaLogic.Chapter10.Countability
public import TopologyViaLogic.Chapter11.ListBilimit
public import TopologyViaLogic.Chapter11.PlotkinHoare

/-!
# Chapter 11: power domains and lists preserve second countability

The remark at the end of Section 9.4, for the constructions of Chapter 11. The power locales of a
spectral locale are presented by generators indexed by its compact opens, and there are countably
many of these if the locale is second countable. The domain of lists is a countable bilimit.
-/

@[expose] public section

open Order

universe u v

namespace TopologyViaLogic.TopSystem

section Power

variable {D : TopSystem.{u, v}}

/-- The Smyth power locale of a second countable spectral locale is second countable. -/
theorem IsSecondCountable.smyth (hD : D.IsSpectral) (h : D.IsSecondCountable) :
    (TopSystem.smyth D).IsSecondCountable := by
  have := hD.coherent
  have := hD.isSecondCountable_iff.1 h
  exact (isPresentedBy_smyth D).isSecondCountable

/-- The Hoare power locale of a second countable spectral locale is second countable. -/
theorem IsSecondCountable.hoare (hD : D.IsSpectral) (h : D.IsSecondCountable) :
    (TopSystem.hoare D).IsSecondCountable := by
  have := hD.coherent
  have := hD.isSecondCountable_iff.1 h
  exact (isPresentedBy_hoare D).isSecondCountable

/-- The Plotkin power locale of a second countable spectral locale is second countable. -/
theorem IsSecondCountable.plotkin (hD : D.IsSpectral) (h : D.IsSecondCountable) :
    haveI := hD.coherent
    (TopSystem.plotkin D).IsSecondCountable := by
  have := hD.coherent
  have := hD.isSecondCountable_iff.1 h
  exact IsPresentedBy.isSecondCountable (D := TopSystem.plotkin D) (isPresentedBy_of _)

/-- The locale `P_PH D` of a second countable spectral locale is second countable. -/
theorem IsSecondCountable.plotkinHoare (hD : D.IsSpectral) (h : D.IsSecondCountable) :
    haveI := hD.coherent
    (TopSystem.plotkinHoare D).IsSecondCountable := by
  have := hD.coherent
  have := hD.isSecondCountable_iff.1 h
  exact IsPresentedBy.isSecondCountable (D := TopSystem.plotkinHoare D) (isPresentedBy_of _)

end Power

/-- The domain of lists over a second countable locale is second countable. -/
theorem IsSecondCountable.listDomain {A : TopSystem.{u, u}} (hA : A.IsLocalic) (hs : A.IsSpatial)
    (hc : A.IsLocallyCompact) (h : A.IsSecondCountable) :
    (TopSystem.listDomain A).IsSecondCountable := by
  have hone : onePoint.{0}.IsSecondCountable :=
    isSecondCountable_ofSpace_iff.2 inferInstance
  exact DomainFunctor.isSecondCountable_of_isBilimit (isBilimit_listDomain hA hs hc)
    fun hD => (hone.add (h.prod hD)).lift

end TopologyViaLogic.TopSystem
