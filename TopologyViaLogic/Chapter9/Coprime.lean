module

public import Mathlib.Order.Preorder.Finite
public import TopologyViaLogic.Chapter9.Spectral

/-!
# Section 9.3, first part: coprime opens and spectral algebraic locales

This file contains Propositions 9.3.1, 9.3.2 and 9.3.5 and the method of quasicoprimes
(Lemma 9.3.9). The duality with algebraic dcpos is in `TopologyViaLogic.Chapter9.StoneDuality`.
-/

@[expose] public section

open Order

universe u v w v₁

namespace TopologyViaLogic

section Coprime

variable {A : Type v} [CompleteLattice A] {a : A}

/-- An element is completely coprime if whenever it is below a join, it is below one of the
elements joined. -/
def IsCompletelyCoprime (a : A) : Prop := ∀ S : Set A, a ≤ sSup S → ∃ s ∈ S, a ≤ s

/-- An element is coprime if this holds for finite joins. -/
def IsCoprimeElem (a : A) : Prop := ∀ S : Finset A, a ≤ S.sup id → ∃ s ∈ S, a ≤ s

/-- It suffices to test coprimeness on joins of zero or two elements. -/
theorem isCoprimeElem_iff :
    IsCoprimeElem a ↔ a ≠ ⊥ ∧ ∀ b c, a ≤ b ⊔ c → a ≤ b ∨ a ≤ c := by
  classical
  constructor
  · refine fun h => ⟨fun ha => ?_, fun b c hbc => ?_⟩
    · obtain ⟨s, hs, _⟩ := h ∅ (by simp [ha])
      simp at hs
    · simpa using h {b, c} (by simpa using hbc)
  · rintro ⟨ha, h⟩ S
    induction S using Finset.induction_on with
    | empty => exact fun h => absurd (le_bot_iff.1 h) ha
    | insert b S _ ih =>
      intro hS
      rw [Finset.sup_insert] at hS
      rcases h _ _ hS with h | h
      · exact ⟨b, by simp, h⟩
      · obtain ⟨s, hs, has⟩ := ih h
        exact ⟨s, by simp [hs], has⟩

theorem isCoprimeElem_iff_supPrime : IsCoprimeElem a ↔ SupPrime a := by
  rw [isCoprimeElem_iff, SupPrime, isMin_iff_eq_bot]

/-- An element is completely coprime iff it is compact and coprime. -/
theorem isCompletelyCoprime_iff : IsCompletelyCoprime a ↔ IsCompactElement a ∧ IsCoprimeElem a := by
  constructor
  · refine fun h => ⟨?_, fun S hS => h S (by rwa [← Finset.sup_id_eq_sSup])⟩
    rw [isCompactElement_iff_le_of_directed_sSup_le]
    exact fun S _ _ hS => h S hS
  · rintro ⟨hc, hp⟩ S hS
    obtain ⟨T, hT, haT⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup a).1 hc S hS
    obtain ⟨s, hs, has⟩ := hp T haT
    exact ⟨s, hT hs, has⟩

theorem IsCompletelyCoprime.compact (h : IsCompletelyCoprime a) : IsCompactElement a :=
  (isCompletelyCoprime_iff.1 h).1

theorem IsCompletelyCoprime.coprime (h : IsCompletelyCoprime a) : IsCoprimeElem a :=
  (isCompletelyCoprime_iff.1 h).2

theorem IsCompletelyCoprime.orderIso {B : Type w} [CompleteLattice B] (h : IsCompletelyCoprime a)
    (e : A ≃o B) : IsCompletelyCoprime (e a) := by
  intro S hS
  obtain ⟨_, ⟨s, hs, rfl⟩, has⟩ := h (e.symm '' S) (by
    rw [sSup_image, ← e.symm.map_sSup]
    exact e.le_symm_apply.2 hS)
  exact ⟨s, hs, e.le_symm_apply.1 has⟩

/-- A compact element that is a join is the join of finitely many of the elements joined. -/
theorem _root_.IsCompactElement.exists_finset_sup_eq (ha : IsCompactElement a) {S : Set A}
    (hS : sSup S = a) : ∃ T : Finset A, ↑T ⊆ S ∧ T.sup id = a := by
  obtain ⟨T, hT, h⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup a).1 ha S hS.ge
  exact ⟨T, hT, le_antisymm (Finset.sup_le fun t ht => hS ▸ le_sSup (hT ht)) h⟩

/-- Proposition 9.3.1. In a coherent frame, it suffices to test an element on binary joins of
compact elements. -/
theorem isCompletelyCoprime_iff_of_coherent {A : Type v} [Frame A] [IsCoherentFrame A] {a : A} :
    IsCompletelyCoprime a ↔ IsCompactElement a ∧ a ≠ ⊥ ∧
      ∀ b c, IsCompactElement b → IsCompactElement c → a = b ⊔ c → a = b ∨ a = c := by
  classical
  constructor
  · intro h
    obtain ⟨hne, hp⟩ := isCoprimeElem_iff.1 h.coprime
    refine ⟨h.compact, hne, fun b c _ _ habc => ?_⟩
    refine (hp b c habc.le).imp (fun h => h.antisymm ?_) fun h => h.antisymm ?_
    · exact habc ▸ le_sup_left
    · exact habc ▸ le_sup_right
  · rintro ⟨hc, hne, h⟩ S hS
    have key : ∀ T : Finset A, (∀ t ∈ T, IsCompactElement t) → a ≤ T.sup id →
        ∃ t ∈ T, a ≤ t := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact fun _ h => absurd (le_bot_iff.1 h) hne
      | insert b T _ ih =>
        intro hT haT
        rw [Finset.sup_insert] at haT
        have hT' : ∀ t ∈ T, IsCompactElement t := fun t ht => hT t (by simp [ht])
        rcases h (a ⊓ b) (a ⊓ T.sup id)
          (IsCoherentFrame.inf_compact _ _ hc (hT b (by simp)))
          (IsCoherentFrame.inf_compact _ _ hc (isCompactElement_finsetSup T id hT'))
          (by rw [← inf_sup_left]; exact (inf_eq_left.2 haT).symm) with h | h
        · exact ⟨b, by simp, inf_eq_left.1 h.symm⟩
        · obtain ⟨t, ht, hat⟩ := ih hT' (inf_eq_left.1 h.symm)
          exact ⟨t, by simp [ht], hat⟩
    have hS' : a ≤ sSup {k | IsCompactElement k ∧ ∃ s ∈ S, k ≤ s} := by
      refine hS.trans (sSup_le fun s hs => ?_)
      rw [← IsCoherentFrame.sSup_compactsBelow s]
      exact sSup_le_sSup fun k hk => ⟨hk.1, s, hs, hk.2⟩
    obtain ⟨T, hT, haT⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup a).1 hc _ hS'
    obtain ⟨t, ht, hat⟩ := key T (fun t ht => (hT ht).1) haT
    obtain ⟨s, hs, hts⟩ := (hT ht).2
    exact ⟨s, hs, hat.trans hts⟩

end Coprime

section Irredundant

variable {A : Type v} [CompleteLattice A]

/-- Definition 9.3.4: a set of elements whose join is irredundant. -/
def IsIrredundant (S : Set A) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≤ b → a = b

theorem isIrredundant_iff_isAntichain {S : Set A} : IsIrredundant S ↔ IsAntichain (· ≤ ·) S :=
  ⟨fun h a ha b hb hne hab => hne (h a ha b hb hab), fun h _ ha _ hb hab => h.eq ha hb hab⟩

/-- An irredundant decomposition of a compact element into coprimes is finite. -/
theorem IsIrredundant.finite {S : Set A} (hS : IsIrredundant S) (hp : ∀ p ∈ S, IsCoprimeElem p)
    (hc : IsCompactElement (sSup S)) : S.Finite := by
  obtain ⟨T, hT, h⟩ := hc.exists_finset_sup_eq rfl
  refine T.finite_toSet.subset fun p hpS => ?_
  obtain ⟨t, ht, hpt⟩ := hp p hpS T (h ▸ le_sSup hpS)
  exact hS p hpS t (hT ht) hpt ▸ ht

/-- Comparison of coprime decompositions of compact elements. -/
theorem sSup_le_sSup_iff_of_coprime {S T : Set A} (hS : ∀ p ∈ S, IsCoprimeElem p)
    (hT : T.Finite) : sSup S ≤ sSup T ↔ ∀ p ∈ S, ∃ q ∈ T, p ≤ q := by
  constructor
  · intro h p hp
    obtain ⟨q, hq, hpq⟩ := hS p hp hT.toFinset (by
      rw [Finset.sup_id_eq_sSup, hT.coe_toFinset]
      exact (le_sSup hp).trans h)
    exact ⟨q, hT.mem_toFinset.1 hq, hpq⟩
  · exact fun h => sSup_le fun p hp => let ⟨q, hq, hpq⟩ := h p hp; hpq.trans (le_sSup hq)

/-- Proposition 9.3.5, uniqueness. -/
theorem IsIrredundant.eq_of_sSup_eq {S T : Set A} (hS : IsIrredundant S) (hT : IsIrredundant T)
    (hSp : ∀ p ∈ S, IsCoprimeElem p) (hTp : ∀ p ∈ T, IsCoprimeElem p) (h : sSup S = sSup T)
    (hc : IsCompactElement (sSup S)) : S = T := by
  have hSf := hS.finite hSp hc
  have hTf := hT.finite hTp (h ▸ hc)
  have h1 := (sSup_le_sSup_iff_of_coprime hSp hTf).1 h.le
  have h2 := (sSup_le_sSup_iff_of_coprime hTp hSf).1 h.ge
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := h1 p hp
    obtain ⟨r, hr, hqr⟩ := h2 q hq
    have := hS p hp r hr (hpq.trans hqr)
    exact (hpq.antisymm (this ▸ hqr)) ▸ hq
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := h2 p hp
    obtain ⟨r, hr, hqr⟩ := h1 q hq
    have := hT p hp r hr (hpq.trans hqr)
    exact (hpq.antisymm (this ▸ hqr)) ▸ hq

/-- Redundant elements can be removed from a finite join. -/
theorem exists_isIrredundant (S : Finset A) :
    ∃ T ⊆ (S : Set A), IsIrredundant T ∧ sSup T = S.sup id := by
  refine ⟨{p | Maximal (· ∈ S) p}, fun p hp => hp.1, fun p hp q hq hpq =>
    hpq.antisymm (hp.2 hq.1 hpq), le_antisymm (sSup_le fun p hp => ?_) (Finset.sup_le ?_)⟩
  · exact Finset.le_sup (f := id) hp.1
  · intro p hp
    obtain ⟨q, hpq, hq⟩ := S.exists_le_maximal hp
    exact hpq.trans (le_sSup hq)

end Irredundant

namespace TopSystem

variable {D : TopSystem.{u, v}}

attribute [local instance] specPreorder

section CoprimePoint

/-- Proposition 9.3.2: the filter `↑p` of a completely coprime open is a point. -/
theorem IsLocalic.exists_coprimePoint (hD : D.IsLocalic) {p : D.Ω} (hp : IsCompletelyCoprime p) :
    ∃ x : D.pt, ∀ a, D.sat x a ↔ p ≤ a := by
  have hF : IsCompletelyPrimeFilter (Set.Ici p) :=
    { toIsFilter := .of_inf (.Ici p) le_top fun _ h _ h' => le_inf h h'
      exists_mem_of_sSup := fun S hS => hp S hS }
  obtain ⟨x, hx⟩ := (isLocalic_iff_bijective.1 hD).2 (pointOfFilter _ hF)
  exact ⟨x, fun a => by rw [hx]; rfl⟩

/-- The point `↑p`. -/
noncomputable def IsLocalic.coprimePoint (hD : D.IsLocalic) {p : D.Ω}
    (hp : IsCompletelyCoprime p) : D.pt := (hD.exists_coprimePoint hp).choose

/-- Proposition 9.3.2 (ii). -/
theorem IsLocalic.sat_coprimePoint (hD : D.IsLocalic) {p : D.Ω} (hp : IsCompletelyCoprime p)
    {a : D.Ω} : D.sat (hD.coprimePoint hp) a ↔ p ≤ a := (hD.exists_coprimePoint hp).choose_spec a

/-- Proposition 9.3.2 (iii). -/
theorem IsLocalic.coprimePoint_spec_iff (hD : D.IsLocalic) {p : D.Ω}
    (hp : IsCompletelyCoprime p) {y : D.pt} : D.Spec (hD.coprimePoint hp) y ↔ D.sat y p :=
  ⟨fun h => h p ((hD.sat_coprimePoint hp).2 le_rfl),
    fun h _ ha => sat_mono ((hD.sat_coprimePoint hp).1 ha) h⟩

/-- In a localic system, a point `x` for which `↑x` is the extent of an open is compact. -/
theorem IsLocalic.isCompactElement_of_extent (hD : D.IsLocalic) {x : D.pt} {a : D.Ω}
    (h : ∀ y, D.sat y a ↔ D.Spec x y) : IsCompactElement x := by
  intro S y hne hd hy hxy
  have := (hD.isJoin_iff_isDisjunction hne hd).1 hy
  obtain ⟨z, hz, hza⟩ := (this a).1 ((h y).2 hxy)
  exact ⟨z, hz, (h z).1 hza⟩

/-- Proposition 9.3.2 (i). -/
theorem IsLocalic.isCompactElement_coprimePoint (hD : D.IsLocalic) {p : D.Ω}
    (hp : IsCompletelyCoprime p) : IsCompactElement (hD.coprimePoint hp) :=
  hD.isCompactElement_of_extent fun _ => (hD.coprimePoint_spec_iff hp).symm

end CoprimePoint

/-- Definition 9.3.3. A spectral locale is spectral algebraic if every compact open is a finite
join of compact coprime opens. -/
structure IsSpectralAlgebraic (D : TopSystem.{u, v}) : Prop extends D.IsSpectral where
  exists_coprimes : ∀ a : D.Ω, IsCompactElement a →
    ∃ S : Finset D.Ω, (∀ p ∈ S, IsCompletelyCoprime p) ∧ S.sup id = a

theorem IsSpectralAlgebraic.of_homeo {E : TopSystem.{w, v}} (hE : E.IsSpectralAlgebraic)
    (h : Homeo D E) : D.IsSpectralAlgebraic where
  toIsSpectral := hE.toIsSpectral.of_homeo h
  exists_coprimes a ha := by
    classical
    obtain ⟨S, hS, h'⟩ := hE.exists_coprimes _ (ha.orderIso h.orderIso.symm)
    refine ⟨S.image h.orderIso, fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact (hS q hq).orderIso _
    · rw [Finset.sup_image, ← h.orderIso.apply_symm_apply a, ← h', map_finset_sup]
      rfl

/-- In a spectral algebraic locale every open is a join of compact coprimes. -/
theorem IsSpectralAlgebraic.sSup_coprimes (hD : D.IsSpectralAlgebraic) (a : D.Ω) :
    sSup {p | IsCompletelyCoprime p ∧ p ≤ a} = a := by
  have := hD.coherent
  refine le_antisymm (sSup_le fun p hp => hp.2) ?_
  conv_lhs => rw [← IsCoherentFrame.sSup_compactsBelow a]
  refine sSup_le fun k hk => ?_
  obtain ⟨S, hS, rfl⟩ := hD.exists_coprimes k hk.1
  exact Finset.sup_le fun p hp => le_sSup ⟨hS p hp, (Finset.le_sup (f := id) hp).trans hk.2⟩

theorem IsSpectralAlgebraic.sat_iff (hD : D.IsSpectralAlgebraic) {x : D.pt} {a : D.Ω} :
    D.sat x a ↔ ∃ p, IsCompletelyCoprime p ∧ p ≤ a ∧ D.sat x p := by
  constructor
  · intro h
    rw [← hD.sSup_coprimes a, sat_sSup] at h
    obtain ⟨p, hp, hx⟩ := h
    exact ⟨p, hp.1, hp.2, hx⟩
  · exact fun ⟨p, _, hp, hx⟩ => sat_mono hp hx

/-- A frame in which every element is a join of completely coprime elements is coherent, and the
compact elements are finite joins of these, as soon as finite meets of completely coprimes are
finite joins of them. -/
theorem isSpectralAlgebraic_of_coprimes (hL : D.IsLocalic)
    (hjoin : ∀ a : D.Ω, sSup {p | IsCompletelyCoprime p ∧ p ≤ a} = a)
    (htop : ∃ T : Finset D.Ω, (∀ p ∈ T, IsCompletelyCoprime p) ∧ T.sup id = ⊤)
    (hinf : ∀ p q : D.Ω, IsCompletelyCoprime p → IsCompletelyCoprime q →
      ∃ T : Finset D.Ω, (∀ r ∈ T, IsCompletelyCoprime r) ∧ T.sup id = p ⊓ q) :
    D.IsSpectralAlgebraic := by
  classical
  have hfin : ∀ a : D.Ω, IsCompactElement a →
      ∃ T : Finset D.Ω, (∀ p ∈ T, IsCompletelyCoprime p) ∧ T.sup id = a := fun a ha => by
    obtain ⟨T, hT, h⟩ := ha.exists_finset_sup_eq (hjoin a)
    exact ⟨T, fun p hp => (hT hp).1, h⟩
  have hcomp : ∀ T : Finset D.Ω, (∀ p ∈ T, IsCompletelyCoprime p) →
      IsCompactElement (T.sup id) := fun T hT =>
    isCompactElement_finsetSup T id fun p hp => (hT p hp).compact
  refine ⟨⟨hL, ⟨fun a => le_antisymm (sSup_le fun k hk => hk.2) ?_, ?_, ?_⟩⟩, hfin⟩
  · conv_lhs => rw [← hjoin a]
    exact sSup_le_sSup fun p hp => ⟨hp.1.compact, hp.2⟩
  · obtain ⟨T, hT, h⟩ := htop
    exact h ▸ hcomp T hT
  · intro a b ha hb
    obtain ⟨S, hS, rfl⟩ := hfin a ha
    obtain ⟨T, hT, rfl⟩ := hfin b hb
    rw [Finset.sup_inf_sup]
    refine isCompactElement_finsetSup _ _ fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨U, hU, h⟩ := hinf p.1 p.2 (hS _ hp1) (hT _ hp2)
    exact (h ▸ hcomp U hU : IsCompactElement (p.1 ⊓ p.2))

/-- Proposition 9.3.5. In a spectral algebraic locale every compact open has a unique irredundant
coprime decomposition. (The book says "spectral", but a spectral locale need not have enough
coprimes for a decomposition to exist.) -/
theorem IsSpectralAlgebraic.existsUnique_decomposition (hD : D.IsSpectralAlgebraic) {a : D.Ω}
    (ha : IsCompactElement a) :
    ∃! S : Set D.Ω, (∀ p ∈ S, IsCoprimeElem p) ∧ IsIrredundant S ∧ sSup S = a := by
  obtain ⟨S, hS, rfl⟩ := hD.exists_coprimes a ha
  obtain ⟨T, hTS, hT, h⟩ := exists_isIrredundant S
  refine ⟨T, ⟨fun p hp => (hS p (hTS hp)).coprime, hT, h⟩, fun U ⟨hUp, hU, h'⟩ => ?_⟩
  exact hU.eq_of_sSup_eq hT hUp (fun p hp => (hS p (hTS hp)).coprime) (h'.trans h.symm)
    (h'.symm ▸ ha)

section Quasicoprime

variable {G : Type w} {R : FreeFrame G → FreeFrame G → Prop} {γ : G → D.Ω}

/-- Every open of a presented locale is a join of finite meets of generators. -/
theorem _root_.TopologyViaLogic.IsPresentedBy.eq_sSup {A : Type v} [Frame A] {γ : G → A}
    (hγ : IsPresentedBy R γ) (a : A) :
    ∃ 𝒮 : Set (Finset G), a = sSup ((fun T => T.inf γ) '' 𝒮) := by
  obtain ⟨h, hb⟩ := hγ
  obtain ⟨x, rfl⟩ := hb.2 a
  obtain ⟨b, rfl⟩ := Fr.mk_surjective x
  refine ⟨{s | OrderDual.toDual s ∈ b.toLowerSet}, ?_⟩
  rw [Fr.lift_mk]
  conv_lhs => rw [b.eq_iSup]
  rw [map_iSup, sSup_image, iSup_subtype]
  refine iSup_congr fun s => iSup_congr fun _ => ?_
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun g _ => FreeFrame.lift_of γ g

/-- A frame with a coherent presentation is coherent. (Here the universe of the generators is
arbitrary.) -/
theorem _root_.TopologyViaLogic.IsPresentedBy.isCoherentFrame {A : Type v} [Frame A] {γ : G → A}
    (hγ : IsPresentedBy R γ) (hR : IsCoherentRel R) : IsCoherentFrame A := by
  obtain ⟨h, hb⟩ := hγ
  have := hR.isCoherentFrame
  exact .of_orderIso (orderIsoOfBijective _ hb)

/-- Lemma 9.3.9, the method of quasicoprimes. Let `D` be a locale with a coherent presentation,
and let `𝒬` be a set of finite sets of generators; the opens `⋀Q` for `Q ∈ 𝒬` are called
quasicoprime. Suppose that (i) the extent of each quasicoprime is of the form `↑x`, and (ii) every
finite meet of generators is a join of quasicoprimes. Then `D` is spectral algebraic, and its
compact coprimes are precisely the quasicoprimes. -/
theorem IsLocalic.quasicoprimes (hL : D.IsLocalic) (hγ : IsPresentedBy R γ)
    (hR : IsCoherentRel R) (𝒬 : Set (Finset G))
    (h1 : ∀ Q ∈ 𝒬, ∃ x : D.pt, ∀ y, D.sat y (Q.inf γ) ↔ D.Spec x y)
    (h2 : ∀ T : Finset G, ∃ 𝒮 ⊆ 𝒬, T.inf γ = sSup ((fun Q => Q.inf γ) '' 𝒮)) :
    D.IsSpectralAlgebraic ∧ ∀ p : D.Ω, IsCompletelyCoprime p ↔ ∃ Q ∈ 𝒬, Q.inf γ = p := by
  have hS : D.IsSpectral := ⟨hL, hγ.isCoherentFrame hR⟩
  have hq : ∀ Q ∈ 𝒬, IsCompletelyCoprime (Q.inf γ) := by
    intro Q hQ S hQS
    obtain ⟨x, hx⟩ := h1 Q hQ
    obtain ⟨s, hs, hxs⟩ := (sat_sSup S).1 (sat_mono hQS ((hx x).2 (.refl x)))
    exact ⟨s, hs, hS.isSpatial.le_of_forall_sat fun y hy => (hx y).1 hy s hxs⟩
  have hjoin (a : D.Ω) : sSup {p | (∃ Q ∈ 𝒬, Q.inf γ = p) ∧ p ≤ a} = a := by
    refine le_antisymm (sSup_le fun p hp => hp.2) ?_
    obtain ⟨𝒮, h𝒮⟩ := hγ.eq_sSup a
    conv_lhs => rw [h𝒮]
    refine sSup_le ?_
    rintro _ ⟨T, hT, rfl⟩
    have hTa : T.inf γ ≤ a := h𝒮 ▸ le_sSup ⟨T, hT, rfl⟩
    obtain ⟨𝒯, h𝒯, h⟩ := h2 T
    change T.inf γ ≤ _
    conv_lhs => rw [h]
    refine sSup_le ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact le_sSup ⟨⟨Q, h𝒯 hQ, rfl⟩, le_trans (h ▸ le_sSup ⟨Q, hQ, rfl⟩) hTa⟩
  refine ⟨⟨hS, fun a ha => ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨T, hT, h⟩ := ha.exists_finset_sup_eq (hjoin a)
    refine ⟨T, fun p hp => ?_, h⟩
    obtain ⟨⟨Q, hQ, rfl⟩, _⟩ := hT hp
    exact hq Q hQ
  · obtain ⟨q, ⟨hq, hqp⟩, hpq⟩ := hp _ (hjoin p).ge
    exact hqp.antisymm hpq ▸ hq
  · rintro ⟨Q, hQ, rfl⟩
    exact hq Q hQ

end Quasicoprime

end TopSystem

end TopologyViaLogic
