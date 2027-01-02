module

public import TopologyViaLogic.Chapter10.FunctionSpaces

/-!
# Section 10.5, second part: Scott domains

A Scott domain is a spectral algebraic locale in which finite meets of compact coprimes are coprime
or `false`; equivalently its points form a bounded complete algebraic dcpo (Theorem 10.5.4). They
are closed under function spaces (Theorem 10.5.7), products, lifting, and separated and coalesced
sums, but not under disjoint sums.
-/

@[expose] public section

open Order

universe u v w u₁ v₁

namespace TopologyViaLogic

section Order

variable {X : Type u} {Y : Type v} [Preorder X] [Preorder Y]

/-- Every subset that is bounded above has a least upper bound. -/
def IsBoundedComplete (X : Type u) [Preorder X] : Prop :=
  ∀ S : Set X, BddAbove S → ∃ x, IsLUB S x

theorem IsBoundedComplete.orderIso (h : IsBoundedComplete X) (e : X ≃o Y) :
    IsBoundedComplete Y := by
  rintro S ⟨u, hu⟩
  obtain ⟨x, hx⟩ := h (e ⁻¹' S) ⟨e.symm u, fun x hx => e.le_symm_apply.2 (hu hx)⟩
  exact ⟨e x, e.isLUB_preimage.1 hx⟩

/-- In an algebraic dcpo, bounded completeness has to be tested only on finite sets of compact
elements. -/
theorem isBoundedComplete_of_finite (hX : IsAlgebraicDcpo X)
    (h : ∀ F : Finset (Compacts X), (∃ u : X, ∀ k ∈ F, k.1 ≤ u) →
      ∃ x : X, ∀ y, x ≤ y ↔ ∀ k ∈ F, k.1 ≤ y) : IsBoundedComplete X := by
  classical
  rintro S ⟨u, hu⟩
  let A : Set X := {x | ∃ F : Finset (Compacts X), (∀ k ∈ F, ∃ s ∈ S, k.1 ≤ s) ∧
    ∀ y, x ≤ y ↔ ∀ k ∈ F, k.1 ≤ y}
  have hF (F : Finset (Compacts X)) (hF : ∀ k ∈ F, ∃ s ∈ S, k.1 ≤ s) :
      ∃ x ∈ A, ∀ y, x ≤ y ↔ ∀ k ∈ F, k.1 ≤ y := by
    obtain ⟨x, hx⟩ := h F ⟨u, fun k hk => let ⟨s, hs, hks⟩ := hF k hk; hks.trans (hu hs)⟩
    exact ⟨x, ⟨F, hF, hx⟩, hx⟩
  obtain ⟨x, hx⟩ := hX.dcpo A (let ⟨x, hx, _⟩ := hF ∅ (by simp); ⟨x, hx⟩) (by
    rintro x ⟨F, h1, h2⟩ y ⟨F', h1', h2'⟩
    obtain ⟨z, hz, hz'⟩ := hF (F ∪ F') fun k hk =>
      (Finset.mem_union.1 hk).elim (h1 k) (h1' k)
    exact ⟨z, hz, (h2 z).2 fun k hk => (hz' z).1 le_rfl k (Finset.mem_union_left _ hk),
      (h2' z).2 fun k hk => (hz' z).1 le_rfl k (Finset.mem_union_right _ hk)⟩)
  refine ⟨x, fun s hs => (hX.isLUB s).2 fun k hk => ?_, fun y hy => hx.2 ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hF {⟨k, hk.1⟩} (by simpa using ⟨s, hs, hk.2⟩)
    exact ((hz' z).1 le_rfl _ (Finset.mem_singleton_self _)).trans (hx.1 hz)
  · rintro z ⟨F, h1, h2⟩
    exact (h2 y).2 fun k hk => let ⟨s, hs, hks⟩ := h1 k hk; hks.trans (hy hs)

/-- Proposition 9.1.6. If a finite set of compact elements has a least upper bound, then this is
compact. No other joins need to exist. -/
theorem isCompactElement_of_isLUB {F : Finset X} (hF : ∀ k ∈ F, IsCompactElement k) {x : X}
    (hx : IsLUB (F : Set X) x) : IsCompactElement x := by
  classical
  intro S u hne hd hu hxu
  have key : ∀ F' ⊆ F, ∃ s ∈ S, ∀ k ∈ F', k ≤ s := by
    intro F'
    induction F' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, hne.some_mem, by simp⟩
    | insert k F' _ ih =>
      intro h
      obtain ⟨s, hs, h1⟩ := ih ((Finset.subset_insert _ _).trans h)
      have hk := h (Finset.mem_insert_self k F')
      obtain ⟨t, ht, hkt⟩ := hF k hk S u hne hd hu ((hx.1 hk).trans hxu)
      obtain ⟨r, hr, hsr, htr⟩ := hd s hs t ht
      exact ⟨r, hr, (Finset.forall_mem_insert _ _ _).2
        ⟨hkt.trans htr, fun l hl => (h1 l hl).trans hsr⟩⟩
  obtain ⟨s, hs, h⟩ := key F subset_rfl
  exact ⟨s, hs, hx.2 h⟩

/-- A bounded complete algebraic dcpo satisfies the condition of Lemma 9.3.6. -/
theorem IsBoundedComplete.twoThirdsSFP (h : IsBoundedComplete X) : TwoThirdsSFP (Compacts X) := by
  classical
  intro S
  by_cases hS : BddAbove ((S.image Subtype.val : Finset X) : Set X)
  · obtain ⟨x, hx⟩ := h _ hS
    have hc : IsCompactElement x := isCompactElement_of_isLUB (fun k hk => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hk
      exact k.2) hx
    refine ⟨{⟨x, hc⟩}, ?_, fun u hu => ⟨_, Finset.mem_singleton_self _, hx.2 ?_⟩⟩
    · rintro m hm s hs
      rw [Finset.mem_singleton.1 hm]
      exact hx.1 (Finset.mem_image_of_mem _ hs)
    · intro k hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
      exact hu l hl
  · refine ⟨∅, by simp, fun u hu => (hS ⟨u.1, fun k hk => ?_⟩).elim⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
    exact hu l hl

end Order

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

/-- In a spatial system, an open whose extent is of the form `↑x` is completely coprime. -/
theorem IsSpatial.isCompletelyCoprime (hD : D.IsSpatial) {p : D.Ω} {x : D.pt}
    (h : ∀ y, D.sat y p ↔ D.Spec x y) : IsCompletelyCoprime p := fun S hS => by
  obtain ⟨s, hs, hxs⟩ := (sat_sSup S).1 (sat_mono hS ((h x).2 (.refl x)))
  exact ⟨s, hs, hD.le_of_forall_sat fun y hy => (h y).1 hy s hxs⟩

/-- Definition 10.5.5: Scott domains, in the localic form of Theorem 10.5.4 (ii). -/
structure IsScottDomain (D : TopSystem.{u, v}) : Prop extends D.IsSpectralAlgebraic where
  coprime_inf : ∀ T : Finset D.Ω, (∀ p ∈ T, IsCompletelyCoprime p) →
    IsCompletelyCoprime (T.inf id) ∨ T.inf id = ⊥

/-- Theorem 10.5.4: a spectral algebraic locale is a Scott domain iff its points form a bounded
complete algebraic dcpo. -/
theorem IsSpectralAlgebraic.isScottDomain_iff (hD : D.IsSpectralAlgebraic) :
    D.IsScottDomain ↔ IsBoundedComplete D.pt := by
  classical
  have hs := hD.toIsSpectral.isSpatial
  constructor
  · refine fun h => isBoundedComplete_of_finite hD.isAlgebraicDcpo_pt fun F ⟨u, hu⟩ => ?_
    have hc (k : Compacts D.pt) := (hD.isCompactElement_pt_iff.1 k.2).choose_spec
    let p (k : Compacts D.pt) : D.Ω := (hD.isCompactElement_pt_iff.1 k.2).choose
    have hp (k : Compacts D.pt) (y : D.pt) : D.sat y (p k) ↔ k.1 ≤ y :=
      ⟨fun h a ha => sat_mono (((hc k).2 a).1 ha) h, fun h => h _ (((hc k).2 _).2 le_rfl)⟩
    have hF (y : D.pt) : D.sat y ((F.image p).inf id) ↔ ∀ k ∈ F, k.1 ≤ y := by
      rw [sat_finsetInf, Finset.forall_mem_image]
      exact forall₂_congr fun k _ => hp k y
    rcases h.coprime_inf (F.image p) (Finset.forall_mem_image.2 fun k _ => (hc k).1) with h | h
    · exact ⟨hD.localic.coprimePoint h, fun y => (hD.localic.coprimePoint_spec_iff h).trans (hF y)⟩
    · have := (hF u).2 hu
      rw [h] at this
      exact (not_sat_bot this).elim
  · refine fun h => ⟨hD, fun T hT => or_iff_not_imp_right.2 fun hne => ?_⟩
    obtain ⟨u, hu⟩ := hs.exists_sat hne
    have hu := (sat_finsetInf T).1 hu
    obtain ⟨x, hx⟩ := h {y | ∃ (p : D.Ω) (hp : p ∈ T), hD.localic.coprimePoint (hT p hp) = y}
      ⟨u, by
        rintro _ ⟨p, hp, rfl⟩
        exact (hD.localic.coprimePoint_spec_iff _).2 (hu p hp)⟩
    refine hs.isCompletelyCoprime (x := x) fun y => ?_
    rw [sat_finsetInf]
    refine ⟨fun hy => hx.2 ?_, fun hy p hp => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hD.localic.coprimePoint_spec_iff _).2 (hy p hp)
    · exact (hD.localic.coprimePoint_spec_iff (hT p hp)).1 (le_trans (hx.1 ⟨p, hp, rfl⟩) hy)

theorem IsScottDomain.isBoundedComplete (hD : D.IsScottDomain) : IsBoundedComplete D.pt :=
  hD.toIsSpectralAlgebraic.isScottDomain_iff.1 hD

/-- A preorder is isomorphic to the points of its Scott topology. -/
def scottIso (X : Type u) [Preorder X] : X ≃o (scottSystem X).pt where
  toEquiv := Equiv.refl X
  map_rel_iff' := spec_scottSystem_iff

/-- Theorem 10.5.4, (i) implies (ii): a bounded complete algebraic dcpo with its Scott topology is a
Scott domain. -/
theorem isScottDomain_scottSystem {X : Type u} [PartialOrder X] (hX : IsAlgebraicDcpo X)
    (h : IsBoundedComplete X) : (scottSystem X).IsScottDomain :=
  (hX.isSpectralAlgebraic h.twoThirdsSFP).isScottDomain_iff.2 (h.orderIso (scottIso X))

theorem IsScottDomain.of_homeo (hE : E.IsScottDomain) (h : Homeo D E)
    (hD : D.IsSpectralAlgebraic) : D.IsScottDomain := by
  refine hD.isScottDomain_iff.2 fun S ⟨u, hu⟩ => ?_
  obtain ⟨y, hy⟩ := hE.isBoundedComplete (h.hom.pt '' S) ⟨h.hom.pt u, by
    rintro _ ⟨x, hx, rfl⟩
    exact h.hom.spec_pt (hu hx)⟩
  refine ⟨h.inv.pt y, fun x hx => ?_, fun z hz => ?_⟩
  · have := h.inv.spec_pt (hy.1 ⟨x, hx, rfl⟩)
    rwa [h.inv_pt_hom_pt] at this
  · have := h.inv.spec_pt (hy.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact h.hom.spec_pt (hz hx)) : E.Spec y (h.hom.pt z))
    rwa [h.inv_pt_hom_pt] at this

/-- Theorem 10.5.4: the Scott domains are precisely the bounded complete algebraic dcpos with their
Scott topologies. -/
theorem isScottDomain_iff_exists {D : TopSystem.{u, u}} : D.IsScottDomain ↔
    ∃ (X : Type u) (_ : PartialOrder X), IsAlgebraicDcpo X ∧ IsBoundedComplete X ∧
      Nonempty (Homeo D (scottSystem X)) := by
  constructor
  · intro hD
    exact ⟨D.pt, hD.localic.specPartialOrder, hD.isAlgebraicDcpo_pt, hD.isBoundedComplete,
      ⟨hD.homeoScott⟩⟩
  · rintro ⟨X, _, hX, hb, ⟨h⟩⟩
    exact (isScottDomain_scottSystem hX hb).of_homeo h
      ((hX.isSpectralAlgebraic hb.twoThirdsSFP).of_homeo h)

/-- The remark after Definition 10.5.5: a non-empty Scott domain has a bottom. -/
theorem IsScottDomain.exists_isBottom (hD : D.IsScottDomain) [Nonempty D.pt] :
    ∃ x, D.IsBottom x := by
  refine hD.toIsSpectral.exists_isBottom_iff.2 ((hD.coprime_inf ∅ (by simp)).resolve_right ?_)
  intro h
  have : D.sat (Classical.arbitrary D.pt) ⊥ := h ▸ sat_top
  exact not_sat_bot this

section Quasicoprime

variable {G : Type w} {R : FreeFrame G → FreeFrame G → Prop} {γ : G → D.Ω}

/-- Lemma 10.5.6, the method of quasicoprimes for Scott domains. -/
theorem IsLocalic.quasicoprimes_scott (hL : D.IsLocalic) (hγ : IsPresentedBy R γ)
    (hR : IsCoherentRel R) (𝒬 : Set (Finset G))
    (h1 : ∀ Q ∈ 𝒬, ∃ x : D.pt, ∀ y, D.sat y (Q.inf γ) ↔ D.Spec x y)
    (h2 : ∀ g, ∃ 𝒮 ⊆ 𝒬, γ g = sSup ((fun Q => Q.inf γ) '' 𝒮))
    (h3 : ∀ ℱ : Finset (Finset G), (∀ Q ∈ ℱ, Q ∈ 𝒬) →
      (∃ Q ∈ 𝒬, (ℱ.inf fun Q => Q.inf γ) = Q.inf γ) ∨ (ℱ.inf fun Q => Q.inf γ) = ⊥) :
    D.IsScottDomain ∧ ∀ p : D.Ω, IsCompletelyCoprime p ↔ ∃ Q ∈ 𝒬, Q.inf γ = p := by
  classical
  obtain ⟨hD, hp⟩ := hL.quasicoprimes hγ hR 𝒬 h1 fun T => by
    have hbot : ∃ 𝒮 ⊆ 𝒬, (⊥ : D.Ω) = sSup ((fun Q => Q.inf γ) '' 𝒮) :=
      ⟨∅, Set.empty_subset _, by simp⟩
    have hq (ℱ : Finset (Finset G)) (h : ∀ Q ∈ ℱ, Q ∈ 𝒬) :
        ∃ 𝒮 ⊆ 𝒬, (ℱ.inf fun Q => Q.inf γ) = sSup ((fun Q => Q.inf γ) '' 𝒮) := by
      rcases h3 ℱ h with ⟨Q, hQ, h⟩ | h
      · exact ⟨{Q}, Set.singleton_subset_iff.2 hQ, by rw [h, Set.image_singleton, sSup_singleton]⟩
      · rwa [h]
    induction T using Finset.induction_on with
    | empty => simpa using hq ∅ (by simp)
    | insert g T _ ih =>
      obtain ⟨𝒮, h𝒮, h⟩ := h2 g
      obtain ⟨𝒯, h𝒯, h'⟩ := ih
      have H (Q Q' : Finset G) : ∃ 𝒰 ⊆ 𝒬, Q ∈ 𝒮 → Q' ∈ 𝒯 →
          Q.inf γ ⊓ Q'.inf γ = sSup ((fun Q => Q.inf γ) '' 𝒰) := by
        by_cases hQ : Q ∈ 𝒮 ∧ Q' ∈ 𝒯
        · obtain ⟨𝒰, h𝒰, e⟩ := hq {Q, Q'} (by
            simpa using ⟨h𝒮 hQ.1, h𝒯 hQ.2⟩)
          exact ⟨𝒰, h𝒰, fun _ _ => by rw [← e, Finset.inf_insert, Finset.inf_singleton]⟩
        · exact ⟨∅, Set.empty_subset _, fun h1 h2 => (hQ ⟨h1, h2⟩).elim⟩
      choose 𝒰 h𝒰 e using H
      refine ⟨⋃ Q ∈ 𝒮, ⋃ Q' ∈ 𝒯, 𝒰 Q Q', by simpa using fun Q _ Q' _ => h𝒰 Q Q', ?_⟩
      rw [Finset.inf_insert, h, h', sSup_inf_sSup]
      apply le_antisymm
      · refine iSup₂_le ?_
        rintro ⟨_, _⟩ ⟨⟨Q, hQ, rfl⟩, ⟨Q', hQ', rfl⟩⟩
        refine (e Q Q' hQ hQ').trans_le (sSup_le_sSup (Set.image_mono ?_))
        exact fun U hU => Set.mem_iUnion₂.2 ⟨Q, hQ, Set.mem_iUnion₂.2 ⟨Q', hQ', hU⟩⟩
      · refine sSup_le ?_
        rintro _ ⟨U, hU, rfl⟩
        obtain ⟨Q, hQ, hU⟩ := Set.mem_iUnion₂.1 hU
        obtain ⟨Q', hQ', hU⟩ := Set.mem_iUnion₂.1 hU
        refine le_trans ?_ (le_iSup₂ (f := fun (p : D.Ω × D.Ω) (_ : p ∈ _) => p.1 ⊓ p.2)
          (Q.inf γ, Q'.inf γ) ⟨⟨Q, hQ, rfl⟩, ⟨Q', hQ', rfl⟩⟩)
        rw [e Q Q' hQ hQ']
        exact le_sSup ⟨U, hU, rfl⟩
  refine ⟨⟨hD, fun T hT => ?_⟩, hp⟩
  choose! Q hQ hQp using fun p hp' => (hp p).1 (hT p hp')
  have hT' : T.inf id = (T.image Q).inf fun Q => Q.inf γ := by
    rw [Finset.inf_image]
    exact Finset.inf_congr rfl fun p hp' => (hQp p hp').symm
  rw [hT', hp]
  exact (h3 (T.image Q) (Finset.forall_mem_image.2 hQ)).imp_left fun ⟨Q, hQ, h⟩ => ⟨Q, hQ, h.symm⟩

end Quasicoprime

section FunSpace

/-- The consistency condition of Theorem 10.5.7. -/
def IsConsistent [IsCoherentFrame E.Ω] (Q : Finset (Compacts D.pt × Compacts E.Ω)) : Prop :=
  ∀ I ⊆ Q, (∃ y : D.pt, ∀ g ∈ I, g.1.1 ≤ y) → (I.inf fun g => g.2.1) ≠ ⊥

/-- The step function `f₀` of Theorem 10.5.7: the least `f` with `f ⊨ [x → p]` for all `(x, p)` in a
consistent set. -/
theorem IsConsistent.exists_least (hD : D.IsSpectralAlgebraic) (hE : E.IsScottDomain) :
    haveI := hE.coherent
    ∀ {Q : Finset (Compacts D.pt × Compacts E.Ω)}, (∀ g ∈ Q, IsCompletelyCoprime g.2.1) →
      IsConsistent Q → ∃ f₀ : Hom D E, ∀ f : Hom D E,
        (funSpace D E).sat f (Q.inf funSpaceGen) ↔ (funSpace D E).Spec f₀ f := by
  classical
  have := hE.coherent
  intro Q hQ hc
  let S (y : D.pt) := Q.filter fun g => g.1.1 ≤ y
  have hS (y : D.pt) : IsCompletelyCoprime ((S y).inf fun g => g.2.1) := by
    have h := hE.coprime_inf ((S y).image fun g => g.2.1) (Finset.forall_mem_image.2 fun g hg =>
      hQ g (Finset.mem_filter.1 hg).1)
    rw [Finset.inf_image] at h
    exact h.resolve_right (hc _ (Finset.filter_subset _ _)
      ⟨y, fun g hg => (Finset.mem_filter.1 hg).2⟩)
  let g₀ (y : D.pt) : E.pt := hE.localic.coprimePoint (hS y)
  have hmono : Monotone g₀ := fun x y hxy => (hE.localic.coprimePoint_spec_iff (hS x)).2
    ((hE.localic.sat_coprimePoint (hS y)).2 (Finset.inf_mono fun g hg => by
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, le_trans hg.2 hxy⟩))
  have hg₀ : UpperScottContinuous g₀ := by
    intro T hne hd y hy
    have key : ∀ F ⊆ S y, ∃ t ∈ T, ∀ g ∈ F, g.1.1 ≤ t := by
      intro F
      induction F using Finset.induction_on with
      | empty => exact fun _ => ⟨_, hne.some_mem, by simp⟩
      | insert g F _ ih =>
        intro h
        obtain ⟨s, hs, h1⟩ := ih ((Finset.subset_insert _ _).trans h)
        have hg := (Finset.mem_filter.1 (h (Finset.mem_insert_self g F))).2
        obtain ⟨t, ht, hgt⟩ := g.1.2 T y hne hd hy hg
        obtain ⟨r, hr, hsr, htr⟩ := hd s hs t ht
        exact ⟨r, hr, (Finset.forall_mem_insert _ _ _).2
          ⟨le_trans hgt htr, fun l hl => le_trans (h1 l hl) hsr⟩⟩
    obtain ⟨t, ht, h⟩ := key _ subset_rfl
    refine ⟨?_, fun z hz => le_trans ?_ (hz ⟨t, ht, rfl⟩)⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hmono (hy.1 hs)
    · refine (hE.localic.coprimePoint_spec_iff (hS y)).2
        ((hE.localic.sat_coprimePoint (hS t)).2 (Finset.inf_mono fun g hg => ?_))
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hg).1, h g hg⟩
  obtain ⟨f₀, hf₀⟩ := (hD.homEquiv hE.toIsSpectralAlgebraic).surjective ⟨g₀, hg₀⟩
  have hf₀ : f₀.pt = g₀ := congrArg Subtype.val hf₀
  refine ⟨f₀, fun f => ?_⟩
  refine sat_inf_iff.trans (Iff.trans ?_ spec_funSpace_iff.symm)
  rw [hf₀]
  constructor
  · intro h y
    refine (hE.localic.coprimePoint_spec_iff (hS y)).2 (sat_inf_iff.2 fun g hg => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    exact f.spec_pt h2 _ (h g h1)
  · intro h g hg
    refine h g.1.1 _ ((hE.localic.sat_coprimePoint (hS g.1.1)).2 ?_)
    exact Finset.inf_le (s := S g.1.1) (f := fun g => g.2.1)
      (Finset.mem_filter.2 ⟨hg, le_refl g.1.1⟩)

/-- Theorem 10.5.7, in a slightly stronger form: `D` need only be spectral algebraic. The function
space is a Scott domain, and its compact coprimes are the opens `⋀ {[x → p] : (x, p) ∈ Q}` for
consistent finite sets `Q` of pairs of a compact point and a compact coprime. -/
theorem IsScottDomain.funSpace_aux (hD : D.IsSpectralAlgebraic) (hE : E.IsScottDomain) :
    haveI := hE.coherent
    (funSpace D E).IsScottDomain ∧ ∀ U : (funSpace D E).Ω, IsCompletelyCoprime U ↔
      ∃ Q : Finset (Compacts D.pt × Compacts E.Ω),
        ((∀ g ∈ Q, IsCompletelyCoprime g.2.1) ∧ IsConsistent Q) ∧ Q.inf funSpaceGen = U := by
  classical
  have := hE.coherent
  refine (isSpectral_funSpace hD hE.toIsSpectralAlgebraic).localic.quasicoprimes_scott
    (isPresentedBy_funSpace hD hE.toIsSpectralAlgebraic) isCoherentRel_funSpaceRel
    {Q | (∀ g ∈ Q, IsCompletelyCoprime g.2.1) ∧ IsConsistent Q}
    (fun Q hQ => hQ.2.exists_least hD hE hQ.1) (fun ⟨x, b⟩ => ?_) fun ℱ hℱ => ?_
  · obtain ⟨T, hT, hTb⟩ := hE.exists_coprimes b.1 b.2
    refine ⟨{Q | ∃ p : Compacts E.Ω, p.1 ∈ T ∧ {(x, p)} = Q}, ?_,
      isSpatial_funSpace.ext fun f => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨by simpa using hT _ hp, fun I hI _ h => ?_⟩
      have h1 : p.1 ≤ I.inf fun g => g.2.1 := Finset.le_inf fun g hg => by
        rw [Finset.mem_singleton.1 (hI hg)]
      obtain ⟨_, h, _⟩ := hT _ hp ∅ (by rw [sSup_empty, ← h]; exact h1)
      exact h
    · rw [sat_sSup]
      change E.sat (Hom.pt f x.1) b.1 ↔ _
      rw [← hTb, sat_finsetSup]
      constructor
      · rintro ⟨p, hp, h⟩
        refine ⟨_, ⟨{(x, ⟨p, (hT p hp).compact⟩)}, ⟨⟨p, (hT p hp).compact⟩, hp, rfl⟩, rfl⟩,
          sat_inf_iff.2 fun g hg => ?_⟩
        rw [Finset.mem_singleton.1 hg]
        exact h
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, h⟩
        exact ⟨p.1, hp, sat_inf_iff.1 h _ (Finset.mem_singleton_self _)⟩
  · have e : (ℱ.inf fun Q => Q.inf funSpaceGen) =
        (ℱ.biUnion id).inf (funSpaceGen : _ → (funSpace D E).Ω) := by
      rw [Finset.inf_biUnion]
      rfl
    rw [e]
    by_cases hc : IsConsistent (ℱ.biUnion id)
    · refine .inl ⟨_, ⟨fun g hg => ?_, hc⟩, rfl⟩
      obtain ⟨Q, hQ, hg⟩ := Finset.mem_biUnion.1 hg
      exact (hℱ Q hQ).1 g hg
    · refine .inr (le_bot_iff.1 (isSpatial_funSpace.le_of_forall_sat fun f hf => ?_))
      unfold IsConsistent at hc
      push Not at hc
      obtain ⟨I, hI, ⟨y, hy⟩, h⟩ := hc
      have : E.sat (f.pt y) (I.inf fun g => g.2.1) := sat_inf_iff.2 fun g hg =>
        f.spec_pt (hy g hg) _ (sat_inf_iff.1 hf g (hI hg))
      rw [h] at this
      exact (not_sat_bot this).elim

/-- Theorem 10.5.7: the function space of two Scott domains is a Scott domain. -/
theorem IsScottDomain.funSpace (hD : D.IsScottDomain) (hE : E.IsScottDomain) :
    (TopSystem.funSpace D E).IsScottDomain := (hE.funSpace_aux hD.toIsSpectralAlgebraic).1

/-- Theorem 10.5.7: the compact coprimes of the function space. -/
theorem isCompletelyCoprime_funSpace_iff (hD : D.IsSpectralAlgebraic) (hE : E.IsScottDomain) :
    haveI := hE.coherent
    ∀ U : (TopSystem.funSpace D E).Ω, IsCompletelyCoprime U ↔
      ∃ Q : Finset (Compacts D.pt × Compacts E.Ω),
        ((∀ g ∈ Q, IsCompletelyCoprime g.2.1) ∧ IsConsistent Q) ∧ Q.inf funSpaceGen = U :=
  (hE.funSpace_aux hD).2

end FunSpace

section Closure

/-- Scott domains are closed under products. -/
theorem IsScottDomain.prod (hD : D.IsScottDomain) (hE : E.IsScottDomain) :
    (TopSystem.prod D E).IsScottDomain := by
  refine (hD.toIsSpectralAlgebraic.prod hE.toIsSpectralAlgebraic).isScottDomain_iff.2 ?_
  rintro (S : Set (D.pt × E.pt)) ⟨u, hu⟩
  have hu (s : D.pt × E.pt) (hs : s ∈ S) := spec_prod_iff.1 (hu hs)
  obtain ⟨x, hx⟩ := hD.isBoundedComplete (Prod.fst '' S) ⟨u.1, by
    rintro _ ⟨s, hs, rfl⟩
    exact (hu s hs).1⟩
  obtain ⟨y, hy⟩ := hE.isBoundedComplete (Prod.snd '' S) ⟨u.2, by
    rintro _ ⟨s, hs, rfl⟩
    exact (hu s hs).2⟩
  refine ⟨(x, y), fun s hs => spec_prod_iff.2 ⟨hx.1 ⟨s, hs, rfl⟩, hy.1 ⟨s, hs, rfl⟩⟩,
    fun z hz => spec_prod_iff.2 ⟨hx.2 ?_, hy.2 ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (spec_prod_iff.1 (hz hs)).1
  · rintro _ ⟨s, hs, rfl⟩
    exact (spec_prod_iff.1 (hz hs)).2

/-- The lifting of a spectral algebraic locale is a Scott domain iff every non-empty set of points
that is bounded above has a least upper bound. The locale itself need not have a bottom. -/
theorem IsSpectralAlgebraic.isScottDomain_lift_iff (hD : D.IsSpectralAlgebraic) :
    (TopSystem.lift D).IsScottDomain ↔
      ∀ S : Set D.pt, S.Nonempty → BddAbove S → ∃ x, IsLUB S x := by
  rw [hD.lift.isScottDomain_iff]
  have hsome {x : D.pt} : ∀ {z : Option D.pt}, (TopSystem.lift D).Spec (some x) z →
      ∃ y, z = some y := by
    rintro (_ | y) hz
    · exact (not_spec_lift_none hz).elim
    · exact ⟨y, rfl⟩
  constructor
  · rintro h S ⟨x₁, hx₁⟩ ⟨u, hu⟩
    obtain ⟨z, hz⟩ := h (some '' S) ⟨some u, by
      rintro _ ⟨s, hs, rfl⟩
      exact spec_lift_some_iff.2 (hu hs)⟩
    obtain ⟨x, rfl⟩ := hsome (hz.1 ⟨x₁, hx₁, rfl⟩)
    refine ⟨x, fun s hs => spec_lift_some_iff.1 (hz.1 ⟨s, hs, rfl⟩), fun y hy =>
      spec_lift_some_iff.1 (hz.2 (?_ : some y ∈ _))⟩
    rintro _ ⟨s, hs, rfl⟩
    exact spec_lift_some_iff.2 (hy hs)
  · rintro h (S : Set (Option D.pt)) ⟨u, hu⟩
    by_cases hS : ∃ x, some x ∈ S
    · obtain ⟨x₁, hx₁⟩ := hS
      obtain ⟨v, rfl⟩ := hsome (hu hx₁)
      obtain ⟨x, hx⟩ := h {x | some x ∈ S} ⟨x₁, hx₁⟩
        ⟨v, fun x hx => spec_lift_some_iff.1 (hu hx)⟩
      refine ⟨some x, ?_, fun z hz => ?_⟩
      · rintro (_ | s) hs
        · exact isBottom_lift.spec _
        · exact spec_lift_some_iff.2 (hx.1 hs)
      · obtain ⟨y, rfl⟩ := hsome (hz hx₁)
        exact spec_lift_some_iff.2 (hx.2 fun s hs => spec_lift_some_iff.1 (hz hs))
    · refine ⟨none, ?_, fun z _ => isBottom_lift.spec z⟩
      rintro (_ | s) hs
      · exact .refl _
      · exact (hS ⟨s, hs⟩).elim

/-- Scott domains are closed under lifting. -/
theorem IsScottDomain.lift (hD : D.IsScottDomain) : (TopSystem.lift D).IsScottDomain :=
  hD.toIsSpectralAlgebraic.isScottDomain_lift_iff.2 fun S _ => hD.isBoundedComplete S

/-- Scott domains are closed under separated sums. This does not follow from closure under lifting,
since the disjoint sum is in general not a Scott domain (`not_isScottDomain_add`). -/
theorem IsScottDomain.sepSum (hD : D.IsScottDomain) (hE : E.IsScottDomain) :
    (TopSystem.sepSum D E).IsScottDomain := by
  refine (hD.toIsSpectralAlgebraic.add hE.toIsSpectralAlgebraic).isScottDomain_lift_iff.2 ?_
  rintro (S : Set (D.pt ⊕ E.pt)) ⟨s₁, hs₁⟩ ⟨u | u, hu⟩
  · have hS : ∀ z : D.pt ⊕ E.pt, (add D E).Spec s₁ z → ∃ x, z = .inl x := by
      rcases s₁ with s₁ | s₁
      · rintro (x | y) h
        · exact ⟨x, rfl⟩
        · exact (not_spec_add_inl_inr h).elim
      · exact (not_spec_add_inr_inl (hu hs₁)).elim
    obtain ⟨x, hx⟩ := hD.isBoundedComplete {x | .inl x ∈ S}
      ⟨u, fun x hx => spec_add_inl_iff.1 (hu hx)⟩
    refine ⟨.inl x, ?_, fun z hz => ?_⟩
    · rintro (s | s) hs
      · exact spec_add_inl_iff.2 (hx.1 hs)
      · exact (not_spec_add_inr_inl (hu hs)).elim
    · obtain ⟨y, rfl⟩ := hS z (hz hs₁)
      exact spec_add_inl_iff.2 (hx.2 fun s hs => spec_add_inl_iff.1 (hz hs))
  · have hS : ∀ z : D.pt ⊕ E.pt, (add D E).Spec s₁ z → ∃ y, z = .inr y := by
      rcases s₁ with s₁ | s₁
      · exact (not_spec_add_inl_inr (hu hs₁)).elim
      · rintro (x | y) h
        · exact (not_spec_add_inr_inl h).elim
        · exact ⟨y, rfl⟩
    obtain ⟨y, hy⟩ := hE.isBoundedComplete {y | .inr y ∈ S}
      ⟨u, fun y hy => spec_add_inr_iff.1 (hu hy)⟩
    refine ⟨.inr y, ?_, fun z hz => ?_⟩
    · rintro (s | s) hs
      · exact (not_spec_add_inl_inr (hu hs)).elim
      · exact spec_add_inr_iff.2 (hy.1 hs)
    · obtain ⟨x, rfl⟩ := hS z (hz hs₁)
      exact spec_add_inr_iff.2 (hy.2 fun s hs => spec_add_inr_iff.1 (hz hs))

/-- Scott domains are not closed under disjoint sums: the disjoint sum of two non-empty systems has
no bottom, and so it is not a Scott domain. -/
theorem not_isScottDomain_add [Nonempty D.pt] [Nonempty E.pt] :
    ¬ (TopSystem.add D E).IsScottDomain := fun h => by
  have : Nonempty (TopSystem.add D E).pt := ⟨.inl (Classical.arbitrary D.pt)⟩
  obtain ⟨x | y, hz⟩ := h.exists_isBottom
  · exact not_spec_add_inl_inr (hz.spec (.inr (Classical.arbitrary E.pt)))
  · exact not_spec_add_inr_inl (hz.spec (.inl (Classical.arbitrary D.pt)))

/-- Scott domains are closed under coalesced sums. -/
theorem IsScottDomain.coal {x₀ : D.pt} {y₀ : E.pt} (hx₀ : D.IsBottom x₀) (hy₀ : E.IsBottom y₀)
    (hD : D.IsScottDomain) (hE : E.IsScottDomain) :
    (TopSystem.coal hx₀ hy₀).IsScottDomain := by
  refine (hD.toIsSpectralAlgebraic.coal hx₀ hy₀ hE.toIsSpectralAlgebraic).isScottDomain_iff.2 ?_
  rintro S ⟨u, hu⟩
  have hu (s) (hs : s ∈ S) := (spec_coal_iff hx₀ hy₀).1 (hu hs)
  obtain ⟨x, hx⟩ := hD.isBoundedComplete ((fun s => s.1.1) '' S) ⟨u.1.1, by
    rintro _ ⟨s, hs, rfl⟩
    exact (hu s hs).1⟩
  obtain ⟨y, hy⟩ := hE.isBoundedComplete ((fun s => s.1.2) '' S) ⟨u.1.2, by
    rintro _ ⟨s, hs, rfl⟩
    exact (hu s hs).2⟩
  have hxu : D.Spec x u.1.1 := hx.2 (by
    rintro _ ⟨s, hs, rfl⟩
    exact (hu s hs).1)
  have hyu : E.Spec y u.1.2 := hy.2 (by
    rintro _ ⟨s, hs, rfl⟩
    exact (hu s hs).2)
  refine ⟨⟨(x, y), u.2.imp
    (fun h a => ⟨fun ha => (h a).1 (hxu a ha), fun ha => ha ▸ sat_top⟩)
    (fun h a => ⟨fun ha => (h a).1 (hyu a ha), fun ha => ha ▸ sat_top⟩)⟩,
    fun s hs => (spec_coal_iff hx₀ hy₀).2 ⟨hx.1 ⟨s, hs, rfl⟩, hy.1 ⟨s, hs, rfl⟩⟩,
    fun z hz => (spec_coal_iff hx₀ hy₀).2 ⟨hx.2 ?_, hy.2 ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ((spec_coal_iff hx₀ hy₀).1 (hz hs)).1
  · rintro _ ⟨s, hs, rfl⟩
    exact ((spec_coal_iff hx₀ hy₀).1 (hz hs)).2

end Closure

end TopSystem

end TopologyViaLogic
