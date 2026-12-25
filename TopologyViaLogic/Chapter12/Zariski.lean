module

public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TopologyViaLogic.Chapter8.FunctionSpace
public import TopologyViaLogic.Chapter12.Quantale

/-!
# Section 12.2: the Zariski spectrum

The Zariski spectrum of a commutative ring is the locale of the universal frame over the quantale
of its ideals. It is homeomorphic to Mathlib's `PrimeSpectrum` (Theorem 12.2.8).
-/

@[expose] public section

open Order TopologicalSpace

universe u

namespace TopologyViaLogic

attribute [local instance] frameMonoid

variable {R : Type u} [CommRing R]

/-- The ideals of a commutative ring form a quantale. -/
instance : IsQuantale (Ideal R) where
  mul_sSup_distrib I S := by simp_rw [sSup_eq_iSup, Ideal.mul_iSup]
  sSup_mul_distrib S I := by simp_rw [sSup_eq_iSup, Ideal.iSup_mul]

/-- The ideals of a commutative ring form a coherent quantale; its compact elements are the finitely
generated ideals. -/
instance : IsCoherentQuantale (Ideal R) where
  sSup_compactsBelow I := by
    refine le_antisymm (sSup_le fun k hk => hk.2) fun r hr => ?_
    have h : Ideal.span {r} ∈ compactsBelow I :=
      ⟨Submodule.singleton_span_isCompactElement r, (Ideal.span_singleton_le_iff_mem I).2 hr⟩
    exact le_sSup h (Ideal.mem_span_singleton_self r)
  one_compact := by
    rw [Ideal.one_eq_top]
    exact Ideal.isCompactElement_top
  mul_compact I J hI hJ :=
    (Submodule.fg_iff_compact _).1
      (Ideal.FG.mul ((Submodule.fg_iff_compact _).2 hI) ((Submodule.fg_iff_compact _).2 hJ))

/-- The prime elements of the quantale of ideals are the prime ideals. -/
theorem isQuantalePrime_ideal_iff {p : Ideal R} : IsQuantalePrime p ↔ p.IsPrime := by
  rw [isQuantalePrime_iff, Ideal.one_eq_top, top_le_iff]
  constructor
  · rintro ⟨h1, h⟩
    refine Ideal.isPrime_iff.2 ⟨h1, fun {x y} hxy => ?_⟩
    simpa [Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_mul_span_singleton, hxy] using
      h (Ideal.span {x}) (Ideal.span {y})
  · intro h
    exact ⟨h.ne_top, fun I J => h.mul_le⟩

namespace TopSystem

/-- Definition 12.2.3. The Zariski spectrum of a commutative ring. -/
def zariskiSpectrum (R : Type u) [CommRing R] : TopSystem.{u, u} := quantaleSpectrum (Ideal R)

/-- Theorem 12.2.8: the Zariski spectrum is a spectral locale. -/
theorem isSpectral_zariskiSpectrum : (zariskiSpectrum R).IsSpectral :=
  isSpectral_quantaleSpectrum Ideal.one_eq_top

/-- Theorem 12.2.8: the points of the Zariski spectrum are the prime ideals. -/
def zariskiPointEquiv : PrimeSpectrum R ≃ (zariskiSpectrum R).pt :=
  Equiv.trans
    { toFun p := ⟨p.asIdeal, isQuantalePrime_ideal_iff.2 p.isPrime⟩
      invFun p := ⟨p.1, isQuantalePrime_ideal_iff.1 p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl } (primePointEquiv (A := Ideal R))

theorem sat_zariskiPointEquiv (p : PrimeSpectrum R) (I : Ideal R) :
    (zariskiSpectrum R).sat (zariskiPointEquiv p) (FrameQuotient.mk I) ↔ ¬ I ≤ p.asIdeal :=
  Iff.rfl

/-- Theorem 12.2.8: the closed sets are those of the form `V(I) = {p | I ≤ p}`. -/
theorem isClosed_zariskiSpectrum_iff {Z : Set (zariskiSpectrum R).pt} :
    IsClosed Z ↔ ∃ I : Ideal R, Z = zariskiPointEquiv '' {p | I ≤ p.asIdeal} := by
  have key (I : Ideal R) : zariskiPointEquiv '' {p | I ≤ p.asIdeal} =
      ((zariskiSpectrum R).extent (FrameQuotient.mk I))ᶜ := by
    ext x
    obtain ⟨p, rfl⟩ := zariskiPointEquiv.surjective x
    rw [zariskiPointEquiv.injective.mem_set_image]
    exact not_not.symm
  constructor
  · rintro ⟨⟨a, ha⟩⟩
    obtain ⟨I, rfl⟩ := FrameQuotient.mk_surjective a
    exact ⟨I, by rw [key, ha, compl_compl]⟩
  · rintro ⟨I, rfl⟩
    rw [key]
    exact (isOpen_extent _).isClosed_compl

/-- Two ideals satisfy `I ≤ J` modulo frames iff `I` lies in the radical of `J`. -/
theorem _root_.TopologyViaLogic.FrameQuotient.mk_le_mk_ideal_iff {I J : Ideal R} :
    FrameQuotient.mk I ≤ FrameQuotient.mk J ↔ I ≤ J.radical := by
  have hs := (isSpectral_zariskiSpectrum (R := R)).isSpatial
  constructor
  · intro h
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p hp => ?_
    by_contra hI
    exact sat_mono (D := zariskiSpectrum R) h
      ((sat_zariskiPointEquiv ⟨p, hp.2⟩ I).2 hI) hp.1
  · intro h
    refine hs.le_of_forall_sat fun x hx => ?_
    obtain ⟨p, rfl⟩ := zariskiPointEquiv.surjective x
    exact fun hJ => hx (h.trans (p.isPrime.radical_le_iff.2 hJ))

/-- An ideal as an open set of prime ideals. -/
def zariskiOpen : QuantaleHom (Ideal R) (Opens (PrimeSpectrum R)) where
  toFun I := ⟨(PrimeSpectrum.zeroLocus I)ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  map_one' := Opens.ext (Set.ext fun p => by
    change ¬ (1 : Ideal R) ≤ p.asIdeal ↔ True
    rw [Ideal.one_eq_top, top_le_iff]
    exact iff_true_intro p.isPrime.ne_top)
  map_mul' I J := Opens.ext (Set.ext fun p => by
    change ¬ I * J ≤ p.asIdeal ↔ ¬ I ≤ p.asIdeal ∧ ¬ J ≤ p.asIdeal
    rw [p.isPrime.mul_le, not_or])
  map_sSup' S := by
    refine Opens.ext (Set.ext fun p => ?_)
    rw [sSup_image]
    simp only [Opens.coe_iSup, Set.mem_iUnion]
    change ¬ sSup S ≤ p.asIdeal ↔ ∃ I, ∃ _ : I ∈ S, ¬ I ≤ p.asIdeal
    simp [sSup_le_iff]

/-- The Zariski spectrum, defined through quantales, is the prime spectrum of Mathlib. -/
noncomputable def primeSpectrumHomeo (R : Type u) [CommRing R] :
    Homeo (ofSpace (PrimeSpectrum R)) (zariskiSpectrum R) :=
  have hpt : ((homFrameEquiv (ofSpace (PrimeSpectrum R)) (FrameQuotient (Ideal R))).symm
      (FrameQuotient.lift zariskiOpen)).pt = zariskiPointEquiv :=
    funext fun p => FrameHom.ext fun x => by
      obtain ⟨I, rfl⟩ := FrameQuotient.mk_surjective x
      rfl
  Homeo.ofBijective ((homFrameEquiv (ofSpace (PrimeSpectrum R)) (FrameQuotient (Ideal R))).symm
      (FrameQuotient.lift zariskiOpen))
    (hpt ▸ (zariskiPointEquiv (R := R)).bijective)
    ⟨fun x y hxy => IsSpatial.ext (isSpectral_zariskiSpectrum (R := R)).isSpatial fun z => by
      obtain ⟨p, rfl⟩ := zariskiPointEquiv.surjective z
      rw [← hpt]
      exact Iff.of_eq (congrArg (fun U : Opens (PrimeSpectrum R) => p ∈ U) hxy),
     fun U => by
      obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
        (Opens.isOpen (α := PrimeSpectrum R) U).isClosed_compl
      exact ⟨FrameQuotient.mk I, Opens.ext (compl_eq_comm.1 hI)⟩⟩

end TopSystem

end TopologyViaLogic
