module

public import TopologyViaLogic.Chapter10.StronglyAlgebraic

/-!
# Section 10.6, third part: the localic side of strong algebraicity

A sublattice of the lattice of compact opens is ICD-closed if it contains the components of the
irredundant coprime decompositions of its elements. A spectral algebraic locale is strongly
algebraic iff every finite set of compact opens is contained in a finite ICD-closed sublattice
(Proposition 10.6.5). This gives the method of quasicoprimes (Lemma 10.6.6). The end of the file has
the presentation of the function space and the description of its coprimes from Theorem 10.6.7.
-/

@[expose] public section

open Order

universe u v w u₁ v₁ w₁

namespace TopologyViaLogic

section Icd

variable {A : Type v} [Frame A]

/-- An ICD-closed sublattice of the lattice of compact elements. -/
structure IsIcdClosed (L : Set A) : Prop where
  compact : ∀ a ∈ L, IsCompactElement a
  bot_mem : ⊥ ∈ L
  top_mem : ⊤ ∈ L
  sup_mem : ∀ a ∈ L, ∀ b ∈ L, a ⊔ b ∈ L
  inf_mem : ∀ a ∈ L, ∀ b ∈ L, a ⊓ b ∈ L
  icd : ∀ T : Set A, IsIrredundant T → (∀ p ∈ T, IsCoprimeElem p) → sSup T ∈ L → T ⊆ L

/-- The joins of subsets of `P`. -/
def joinsOf (P : Set A) : Set A := {a | ∃ T ⊆ P, sSup T = a}

theorem mem_joinsOf_iff {P : Set A} {a : A} : a ∈ joinsOf P ↔ a ≤ sSup {p ∈ P | p ≤ a} := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact sSup_le_sSup fun p hp => ⟨hT hp, le_sSup hp⟩
  · intro h
    have h1 : ∀ p ∈ {p ∈ P | p ≤ a}, p ≤ a := fun _ h => h.2
    exact ⟨{p ∈ P | p ≤ a}, Set.sep_subset _ _, (sSup_le h1).antisymm h⟩

theorem sSup_mem_joinsOf {P W : Set A} (hW : W ⊆ joinsOf P) : sSup W ∈ joinsOf P :=
  mem_joinsOf_iff.2 (sSup_le fun _ hw => (mem_joinsOf_iff.1 (hW hw)).trans
    (sSup_le_sSup fun _ hp => ⟨hp.1, hp.2.trans (le_sSup hw)⟩))

theorem mem_joinsOf_of_mem {P : Set A} {p : A} (hp : p ∈ P) : p ∈ joinsOf P :=
  ⟨{p}, Set.singleton_subset_iff.2 hp, sSup_singleton⟩

/-- A finite set of compact coprimes generates a finite ICD-closed sublattice by joins alone, if the
finite meets of its members are joins of members. -/
theorem isIcdClosed_joinsOf {P : Set A} (hf : P.Finite) (hP : ∀ p ∈ P, IsCompletelyCoprime p)
    (htop : ⊤ ∈ joinsOf P) (hinf : ∀ p ∈ P, ∀ q ∈ P, p ⊓ q ∈ joinsOf P) :
    (joinsOf P).Finite ∧ IsIcdClosed (joinsOf P) := by
  refine ⟨hf.powerset.image sSup, ?_, ⟨∅, Set.empty_subset _, sSup_empty⟩, htop, ?_, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    have hTf := hf.subset hT
    have := isCompactElement_finsetSup hTf.toFinset id fun p hp =>
      (hP p (hT (hTf.mem_toFinset.1 hp))).compact
    rwa [Finset.sup_id_eq_sSup, hTf.coe_toFinset] at this
  · intro a ha b hb
    have := sSup_mem_joinsOf (W := {a, b}) (Set.insert_subset ha (Set.singleton_subset_iff.2 hb))
    rwa [sSup_pair] at this
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    rw [sSup_inf_sSup, ← sSup_image]
    refine sSup_mem_joinsOf ?_
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact hinf p (hS hp) q (hT hq)
  · rintro T hT hTp ⟨S, hS, h⟩ t ht
    have hSf := hf.subset hS
    obtain ⟨p, hp, htp⟩ := hTp t ht hSf.toFinset (by
      rw [Finset.sup_id_eq_sSup, hSf.coe_toFinset, h]
      exact le_sSup ht)
    have hp := hSf.mem_toFinset.1 hp
    obtain ⟨t', ht', hpt'⟩ := hP p (hS hp) T (h ▸ le_sSup hp)
    obtain rfl := hT t ht t' ht' (htp.trans hpt')
    exact (htp.antisymm hpt' : t = p) ▸ mem_joinsOf_of_mem (hS hp)

end Icd

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

section Icd

variable (hD : D.IsSpectralAlgebraic)

include hD

theorem IsSpectralAlgebraic.cop_injective : Function.Injective hD.cop := fun _ _ h =>
  Subtype.ext (hD.localic.specPartialOrder.le_antisymm _ _
    (hD.sat_cop.1 (h ▸ hD.cop_le_iff.1 le_rfl)) (hD.sat_cop.1 (h ▸ hD.cop_le_iff.1 le_rfl)))

/-- Proposition 10.6.5: finite sets of compact points have finite MUB-closures iff finite sets of
compact opens generate finite ICD-closed sublattices. -/
theorem IsSpectralAlgebraic.hasFiniteMubClosures_iff : HasFiniteMubClosures D.pt ↔
    ∀ F : Set D.Ω, F.Finite → (∀ a ∈ F, IsCompactElement a) →
      ∃ L : Set D.Ω, L.Finite ∧ IsIcdClosed L ∧ F ⊆ L := by
  let _ := hD.localic.specPartialOrder
  have hs := hD.toIsSpectral.isSpatial
  have hX := hD.isCoherentAlgebraic
  constructor
  · intro h F hF hFc
    choose! T hT hTa using hD.exists_coprimes
    let S : Set (Compacts D.pt) := hD.cop ⁻¹' ⋃ a ∈ F, (T a : Set D.Ω)
    have hSf : S.Finite := (hF.biUnion fun a _ => (T a).finite_toSet).preimage
      hD.cop_injective.injOn
    have hSc : ∀ s ∈ Subtype.val '' S, IsCompactElement s := by
      rintro _ ⟨s, _, rfl⟩
      exact s.2
    have hM := isMubClosed_mubClosure hX hSc
    have hMf := h _ (hSf.image _) hSc
    let P : Set D.Ω := hD.cop '' (Subtype.val ⁻¹' mubClosure (Subtype.val '' S))
    have hPf : P.Finite := (hMf.preimage Subtype.val_injective.injOn).image _
    have hP {m : D.pt} (hm : m ∈ mubClosure (Subtype.val '' S)) :
        hD.cop ⟨m, hM.compact m hm⟩ ∈ P := ⟨_, hm, rfl⟩
    obtain ⟨h1, h2⟩ := isIcdClosed_joinsOf hPf (by
      rintro _ ⟨k, _, rfl⟩
      exact hD.isCompletelyCoprime_cop k) (mem_joinsOf_iff.2 (hs.le_of_forall_sat fun y _ => by
        obtain ⟨m, hm, hmy⟩ := hM.nonempty_below hX y
        exact (sat_sSup _).2 ⟨_, ⟨hP hm, le_top⟩, hD.sat_cop.2 hmy⟩)) (by
      rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
      refine mem_joinsOf_iff.2 (hs.le_of_forall_sat fun y hy => ?_)
      obtain ⟨h1, h2⟩ := sat_inf.1 hy
      obtain ⟨m, ⟨hm, hmy⟩, hkm, hlm⟩ := hM.directedOn_below hX y k.1 ⟨hk, hD.sat_cop.1 h1⟩
        l.1 ⟨hl, hD.sat_cop.1 h2⟩
      exact (sat_sSup _).2 ⟨_, ⟨hP hm, hD.cop_le_iff.2
        (sat_inf.2 ⟨hD.sat_cop.2 hkm, hD.sat_cop.2 hlm⟩)⟩, hD.sat_cop.2 hmy⟩)
    refine ⟨joinsOf P, h1, h2, fun a ha => ⟨T a, fun p hp => ?_, ?_⟩⟩
    · obtain ⟨k, rfl⟩ := hD.exists_cop (hT a (hFc a ha) p hp)
      exact ⟨k, subset_mubClosure ⟨k, Set.mem_iUnion₂.2 ⟨a, ha, hp⟩, rfl⟩, rfl⟩
    · rw [← Finset.sup_id_eq_sSup, hTa a (hFc a ha)]
  · intro h S hSf hSc
    obtain ⟨L, hLf, hL, hSL⟩ := h (hD.cop '' (Subtype.val ⁻¹' S))
      ((hSf.preimage Subtype.val_injective.injOn).image _) (by
        rintro _ ⟨k, _, rfl⟩
        exact (hD.isCompletelyCoprime_cop k).compact)
    refine ((hLf.preimage hD.cop_injective.injOn).image Subtype.val).subset
      (mubClosure_subset (fun s hs => ⟨⟨s, hSc s hs⟩, hSL ⟨_, hs, rfl⟩, rfl⟩) ?_)
    intro T hT hTf x hx
    have hTc : ∀ t ∈ T, IsCompactElement t := fun t ht => by
      obtain ⟨k, _, rfl⟩ := hT ht
      exact k.2
    have H (t : D.pt) : ∃ a : D.Ω, t ∈ T → a ∈ L ∧ ∀ y, D.sat y a ↔ t ≤ y := by
      by_cases ht : t ∈ T
      · obtain ⟨k, hk, rfl⟩ := hT ht
        exact ⟨hD.cop k, fun _ => ⟨hk, fun y => hD.sat_cop⟩⟩
      · exact ⟨⊤, fun h => (ht h).elim⟩
    choose c hc using H
    have hb : hTf.toFinset.inf c ∈ L := Finset.inf_induction hL.top_mem
      (fun a ha b hb => hL.inf_mem a ha b hb) fun t ht => (hc t (hTf.mem_toFinset.1 ht)).1
    let Q : Set D.Ω := hD.cop '' {k | IsMub T k.1}
    have hQ : sSup Q = hTf.toFinset.inf c := hs.ext fun y => by
      rw [sat_sSup, sat_inf_iff]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, hy⟩ t ht
        have ht := hTf.mem_toFinset.1 ht
        exact ((hc t ht).2 y).2 (le_trans (hk.1 ht) (hD.sat_cop.1 hy))
      · intro hy
        obtain ⟨m, hmy, hm⟩ := (finite_mub hX hTf hTc).2 y fun t ht =>
          ((hc t ht).2 y).1 (hy t (hTf.mem_toFinset.2 ht))
        exact ⟨_, ⟨⟨m, hm.isCompactElement hX hTf hTc⟩, hm, rfl⟩, hD.sat_cop.2 hmy⟩
    have hsub := hL.icd Q (by
      rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hkl
      have hlk : l.1 ≤ k.1 := hD.sat_cop.1 (hD.cop_le_iff.1 hkl)
      exact congrArg hD.cop (Subtype.ext ((hk.2 hl.1 hlk).antisymm hlk))) (by
      rintro _ ⟨k, _, rfl⟩
      exact (hD.isCompletelyCoprime_cop k).coprime) (hQ ▸ hb)
    exact ⟨⟨x, hx.isCompactElement hX hTf hTc⟩, hsub ⟨_, hx, rfl⟩, rfl⟩

/-- Proposition 10.6.5. -/
theorem IsSpectralAlgebraic.isStronglyAlgebraic_iff_icd : D.IsStronglyAlgebraic ↔
    ∀ F : Set D.Ω, F.Finite → (∀ a ∈ F, IsCompactElement a) →
      ∃ L : Set D.Ω, L.Finite ∧ IsIcdClosed L ∧ F ⊆ L :=
  ⟨fun h => hD.hasFiniteMubClosures_iff.1 h.finite_mubClosure,
    fun h => ⟨hD, hD.hasFiniteMubClosures_iff.2 h⟩⟩

end Icd

section Quasicoprime

variable {G : Type w} {R : FreeFrame G → FreeFrame G → Prop} {γ : G → D.Ω}
  {ι : Type w₁} [Finite ι] {F : ι → TopSystem.{u₁, v₁}}

/-- Lemma 10.6.6, the method of quasicoprimes for strongly algebraic locales. The generators are
identified, by the injection `c`, with tuples of compact opens of the strongly algebraic locales
`F j`. In condition (ii) the sublattice `L j` is allowed to be any ICD-closed sublattice containing
the `j`-th components of `S`; it suffices to consider the least one. -/
theorem IsLocalic.quasicoprimes_strong (hL : D.IsLocalic) (hγ : IsPresentedBy R γ)
    (hR : IsCoherentRel R) (hF : ∀ j, (F j).IsStronglyAlgebraic) {c : G → ∀ j, (F j).Ω}
    (hc : Function.Injective c) (hcc : ∀ g j, IsCompactElement (c g j)) (𝒬 : Set (Finset G))
    (h1 : ∀ Q ∈ 𝒬, ∃ x : D.pt, ∀ y, D.sat y (Q.inf γ) ↔ D.Spec x y)
    (h2 : ∀ (S : Finset G) (L : ∀ j, Set (F j).Ω), (∀ j, IsIcdClosed (L j)) →
      (∀ g ∈ S, ∀ j, c g j ∈ L j) → ∃ 𝒮 ⊆ 𝒬, (∀ Q ∈ 𝒮, ∀ g ∈ Q, ∀ j, c g j ∈ L j) ∧
        S.inf γ = sSup ((fun Q => Q.inf γ) '' 𝒮)) :
    D.IsStronglyAlgebraic ∧ ∀ p : D.Ω, IsCompletelyCoprime p ↔ ∃ Q ∈ 𝒬, Q.inf γ = p := by
  classical
  have hlat (W : Set G) (hW : W.Finite) : ∃ L : ∀ j, Set (F j).Ω, (∀ j, (L j).Finite) ∧
      (∀ j, IsIcdClosed (L j)) ∧ ∀ g ∈ W, ∀ j, c g j ∈ L j := by
    choose L h1 h2 h3 using fun j =>
      (hF j).toIsSpectralAlgebraic.isStronglyAlgebraic_iff_icd.1 (hF j) ((fun g => c g j) '' W)
        (hW.image _) (by
          rintro _ ⟨g, _, rfl⟩
          exact hcc g j)
    exact ⟨L, h1, h2, fun g hg j => h3 j ⟨g, hg, rfl⟩⟩
  obtain ⟨hD, hp⟩ := hL.quasicoprimes hγ hR 𝒬 h1 fun T => by
    obtain ⟨L, _, hL, hT⟩ := hlat T T.finite_toSet
    obtain ⟨𝒮, h𝒮, _, h⟩ := h2 T L hL hT
    exact ⟨𝒮, h𝒮, h⟩
  refine ⟨hD.isStronglyAlgebraic_iff_icd.2 fun 𝓕 h𝓕 h𝓕c => ?_, hp⟩
  have H (a : D.Ω) (ha : IsCompactElement a) : ∃ (W : Finset G) (𝒯 : Set (Finset G)),
      (∀ T ∈ 𝒯, T ⊆ W) ∧ a = sSup ((fun T => T.inf γ) '' 𝒯) := by
    obtain ⟨𝒮, h𝒮⟩ := hγ.eq_sSup a
    obtain ⟨U, hU, hUa⟩ := ha.exists_finset_sup_eq h𝒮.symm
    choose! t _ ht using hU
    refine ⟨U.biUnion t, t '' U, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact Finset.subset_biUnion_of_mem t hx
    · rw [← hUa, Finset.sup_id_eq_sSup, Set.image_image]
      conv_lhs => rw [← Set.image_id (U : Set D.Ω)]
      exact congrArg sSup (Set.image_congr fun x hx => (ht hx).symm)
  choose! W 𝒯 hW h𝒯 using H
  obtain ⟨L, hLf, hL, hWL⟩ := hlat (⋃ a ∈ 𝓕, (W a : Set G))
    (h𝓕.biUnion fun a _ => (W a).finite_toSet)
  let G' : Set G := {g | ∀ j, c g j ∈ L j}
  have hG' : G'.Finite := Set.Finite.of_injOn (f := c) (t := {x | ∀ j, x j ∈ L j})
    (fun _ hg => hg) hc.injOn (Set.Finite.pi' hLf)
  let P : Set D.Ω := (fun Q : Finset G => Q.inf γ) '' {Q | Q ∈ 𝒬 ∧ ∀ g ∈ Q, g ∈ G'}
  have hPf : P.Finite := by
    refine Set.Finite.image _ (hG'.toFinset.powerset.finite_toSet.subset fun Q hQ => ?_)
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun g hg => hG'.mem_toFinset.2 (hQ.2 g hg))
  have key (S : Finset G) (hS : ∀ g ∈ S, g ∈ G') : S.inf γ ∈ joinsOf P := by
    obtain ⟨𝒮, h𝒮, h, e⟩ := h2 S L hL hS
    exact ⟨_, Set.image_mono fun Q hQ => ⟨h𝒮 hQ, h Q hQ⟩, e.symm⟩
  obtain ⟨h3, h4⟩ := isIcdClosed_joinsOf hPf (by
    rintro _ ⟨Q, hQ, rfl⟩
    exact (hp _).2 ⟨Q, hQ.1, rfl⟩) (by simpa using key ∅ (by simp)) (by
    rintro _ ⟨Q, hQ, rfl⟩ _ ⟨Q', hQ', rfl⟩
    change Q.inf γ ⊓ Q'.inf γ ∈ _
    rw [← Finset.inf_union]
    exact key _ fun g hg => (Finset.mem_union.1 hg).elim (hQ.2 g) (hQ'.2 g))
  refine ⟨joinsOf P, h3, h4, fun a ha => ?_⟩
  rw [h𝒯 a (h𝓕c a ha)]
  refine sSup_mem_joinsOf ?_
  rintro _ ⟨T, hT, rfl⟩
  exact key T fun g hg => hWL g (Set.mem_iUnion₂.2 ⟨a, ha, hW a (h𝓕c a ha) T hT hg⟩)

end Quasicoprime

section FunSpace

/-- The compact coprime open `↑k`, as an element of `KΩD`. -/
noncomputable abbrev IsSpectralAlgebraic.copK (hD : D.IsSpectralAlgebraic) (k : Compacts D.pt) :
    Compacts D.Ω := ⟨hD.cop k, (hD.isCompletelyCoprime_cop k).compact⟩

variable (hD : D.IsSpectralAlgebraic)

include hD in
theorem IsSpectralAlgebraic.exists_funOpen (a : Compacts D.Ω) (b : E.Ω) :
    ∃ U : (funSpace D E).Ω, ∀ f : Hom D E, (funSpace D E).sat f U ↔ a.1 ≤ f.Ω b := by
  obtain ⟨T, hT, hTa⟩ := hD.exists_coprimes a.1 a.2
  refine ⟨T.attach.inf fun p => ptOpen (hD.localic.coprimePoint (hT p.1 p.2)) b, fun f => ?_⟩
  refine sat_inf_iff.trans ?_
  rw [← hTa, Finset.sup_le_iff]
  constructor
  · exact fun h p hp => (hD.localic.sat_coprimePoint (hT p hp)).1
      ((f.sat_iff _ b).2 (h ⟨p, hp⟩ (Finset.mem_attach _ _)))
  · exact fun h p _ => (f.sat_iff _ b).1 ((hD.localic.sat_coprimePoint (hT p.1 p.2)).2 (h p.1 p.2))

/-- The open `[a, b]` of the function space, for a compact open `a` of `D` and an open `b` of
`E`. -/
noncomputable def IsSpectralAlgebraic.funOpen (a : Compacts D.Ω) (b : E.Ω) : (funSpace D E).Ω :=
  (hD.exists_funOpen a b).choose

/-- Theorem 10.6.7: `f ⊨ [a, b]` iff `a ≤ Ωf(b)`. -/
theorem IsSpectralAlgebraic.sat_funOpen {a : Compacts D.Ω} {b : E.Ω} {f : Hom D E} :
    (funSpace D E).sat f (hD.funOpen a b) ↔ a.1 ≤ f.Ω b := (hD.exists_funOpen a b).choose_spec f

/-- The isomorphism with the generators of Theorem 10.5.3: `[x → b] = [↑x, b]`. -/
theorem IsSpectralAlgebraic.funOpen_cop (k : Compacts D.pt) (b : E.Ω) :
    hD.funOpen (hD.copK k) b = ptOpen k.1 b := isSpatial_funSpace.ext fun f =>
  hD.sat_funOpen.trans (hD.cop_le_iff.trans (f.sat_iff _ _))

variable (D E) in
/-- The relations of Theorem 10.6.7. The generator `(a, b)` is `[a, b]`. The equations of the book
are split into inequalities, and finite joins and meets into empty and binary ones. -/
inductive HomRel [IsCoherentFrame D.Ω] [IsCoherentFrame E.Ω] :
    FreeFrame (Compacts D.Ω × Compacts E.Ω) → FreeFrame (Compacts D.Ω × Compacts E.Ω) → Prop
  | anti (a a' b) (h : a ≤ a') : HomRel (.of (a', b)) (.of (a, b))
  | sup_left (a a' b) : HomRel (.of (a, b) ⊓ .of (a', b)) (.of (a ⊔ a', b))
  | bot_left (b) : HomRel ⊤ (.of (⊥, b))
  | mono (a b b') (h : b ≤ b') : HomRel (.of (a, b)) (.of (a, b'))
  | sup_right (p b b') (hp : IsCompletelyCoprime p.1) :
      HomRel (.of (p, b ⊔ b')) (.of (p, b) ⊔ .of (p, b'))
  | bot_right (p) (hp : IsCompletelyCoprime p.1) : HomRel (.of (p, ⊥)) ⊥
  | inf_right (a b b') : HomRel (.of (a, b) ⊓ .of (a, b')) (.of (a, b ⊓ b'))
  | top_right (a) : HomRel ⊤ (.of (a, ⊤))

theorem isCoherentRel_homRel [IsCoherentFrame D.Ω] [IsCoherentFrame E.Ω] :
    IsCoherentRel (HomRel D E) := by
  rintro _ _ (_ | _ | _ | _ | _ | _ | _ | _)
  exacts [⟨.of _, .of _⟩, ⟨.inf (.of _) (.of _), .of _⟩, ⟨.top, .of _⟩, ⟨.of _, .of _⟩,
    ⟨.of _, .sup (.of _) (.of _)⟩, ⟨.of _, .bot⟩, ⟨.inf (.of _) (.of _), .of _⟩, ⟨.top, .of _⟩]

/-- Theorem 10.6.7: the presentation of the function space by the opens `[a, b]`. -/
theorem isPresentedBy_funSpace_hom (hE : E.IsSpectralAlgebraic) :
    haveI := hD.coherent
    haveI := hE.coherent
    IsPresentedBy (HomRel D E) fun p => (hD.funOpen p.1 p.2.1 : (funSpace D E).Ω) := by
  have := hD.coherent
  have := hE.coherent
  have hs := isSpatial_funSpace (D := D) (E := E)
  have hf (f : Hom D E) (a : Compacts D.Ω) (b : E.Ω) :
      (funSpace D E).sat f (hD.funOpen a b) ↔ a.1 ≤ f.Ω b := hD.sat_funOpen
  refine isPresentedBy_of_points isCoherentRel_homRel (hs.validates ?_) ?_
    fun U => hs.exists_eq_sSup fun f hU => ?_
  · rintro f _ _ (⟨a, a', b, h⟩ | ⟨a, a', b⟩ | b | ⟨a, b, b', h⟩ | ⟨p, b, b', hp⟩ | ⟨p, hp⟩ |
      ⟨a, b, b'⟩ | a) <;>
      simp only [map_inf, map_sup, map_top, map_bot, FreeFrame.lift_of]
    · exact fun h' => (hf f a b.1).2 (le_trans h ((hf f a' b.1).1 h'))
    · exact fun h => (hf f _ b.1).2 (sup_le ((hf f a b.1).1 h.1) ((hf f a' b.1).1 h.2))
    · exact fun _ => (hf f ⊥ b.1).2 bot_le
    · exact fun h' => (hf f a b'.1).2 (((hf f a b.1).1 h').trans (OrderHomClass.mono f.Ω h))
    · intro h
      have h' := (hf f p (b ⊔ b').1).1 h
      change p.1 ≤ f.Ω (b.1 ⊔ b'.1) at h'
      rw [map_sup] at h'
      exact ((isCoprimeElem_iff.1 hp.coprime).2 _ _ h').imp (hf f p b.1).2 (hf f p b'.1).2
    · intro h
      have h' := (hf f p (⊥ : Compacts E.Ω).1).1 h
      change p.1 ≤ f.Ω ⊥ at h'
      rw [map_bot] at h'
      exact ((isCoprimeElem_iff.1 hp.coprime).1 (le_bot_iff.1 h')).elim
    · intro h
      refine (hf f a (b ⊓ b').1).2 ?_
      change a.1 ≤ f.Ω (b.1 ⊓ b'.1)
      rw [map_inf]
      exact le_inf ((hf f a b.1).1 h.1) ((hf f a b'.1).1 h.2)
    · refine fun _ => (hf f a (⊤ : Compacts E.Ω).1).2 ?_
      change a.1 ≤ f.Ω ⊤
      rw [map_top]
      exact le_top
  · intro φ hφ
    have anti {a a' : Compacts D.Ω} {b : Compacts E.Ω} (h : a ≤ a') : φ (a', b) → φ (a, b) := by
      have := hφ _ _ (.anti a a' b h)
      rw [FreeFrame.lift_of, FreeFrame.lift_of] at this
      exact this
    have supl {a a' : Compacts D.Ω} {b : Compacts E.Ω} : φ (a, b) ∧ φ (a', b) → φ (a ⊔ a', b) := by
      have := hφ _ _ (.sup_left a a' b)
      rw [map_inf, FreeFrame.lift_of, FreeFrame.lift_of, FreeFrame.lift_of] at this
      exact this
    have botl (b : Compacts E.Ω) : φ (⊥, b) := by
      have := hφ _ _ (.bot_left b)
      rw [map_top, FreeFrame.lift_of] at this
      exact this trivial
    obtain ⟨f, hφf⟩ := exists_hom_of_validates hD hE (fun q => φ (hD.copK q.1, q.2)) (by
      rintro _ _ (⟨x, y, b, hxy⟩ | ⟨x, h⟩ | x)
      · simp only [FreeFrame.lift_of]
        exact anti (show hD.cop y ≤ hD.cop x from hD.cop_le_iff.2 (hD.sat_cop.2 hxy))
      · refine validates_sublatticeRel_iff.2 ⟨?_, fun b b' => ?_, fun b b' => ?_⟩ _ _ h
        · have := hφ _ _ (.bot_right (hD.copK x) (hD.isCompletelyCoprime_cop x))
          rw [map_bot, FreeFrame.lift_of] at this
          exact le_bot_iff.1 this
        · have h1 := hφ _ _ (.inf_right (hD.copK x) b b')
          have h2 := hφ _ _ (.mono (hD.copK x) (b ⊓ b') b inf_le_left)
          have h3 := hφ _ _ (.mono (hD.copK x) (b ⊓ b') b' inf_le_right)
          rw [map_inf] at h1
          simp only [FreeFrame.lift_of] at h1 h2 h3
          exact le_antisymm (le_inf h2 h3) h1
        · have h1 := hφ _ _ (.sup_right (hD.copK x) b b' (hD.isCompletelyCoprime_cop x))
          have h2 := hφ _ _ (.mono (hD.copK x) b (b ⊔ b') le_sup_left)
          have h3 := hφ _ _ (.mono (hD.copK x) b' (b ⊔ b') le_sup_right)
          rw [map_sup] at h1
          simp only [FreeFrame.lift_of] at h1 h2 h3
          exact le_antisymm h1 (sup_le h2 h3)
      · have := hφ _ _ (.top_right (hD.copK x))
        rw [map_top, FreeFrame.lift_of] at this ⊢
        exact this)
    refine ⟨f, fun ⟨a, b⟩ => (hf f a b.1).trans ?_⟩
    have hk (k : Compacts D.pt) : hD.cop k ≤ f.Ω b.1 ↔ φ (hD.copK k, b) :=
      hD.cop_le_iff.trans ((f.sat_iff _ _).trans (hφf (k, b)))
    obtain ⟨T, hT, hTa⟩ := hD.exists_coprimes a.1 a.2
    constructor
    · intro h
      have key : ∀ S ⊆ T, ∀ c : Compacts D.Ω, c.1 = S.sup id → φ (c, b) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _ c hc
          obtain rfl : c = ⊥ := Subtype.ext hc
          exact botl b
        | insert p S _ ih =>
          intro hS c hc
          have hpT := hS (Finset.mem_insert_self p S)
          have hS' := (Finset.subset_insert p S).trans hS
          obtain ⟨k, hkp⟩ := hD.exists_cop (hT p hpT)
          let c' : Compacts D.Ω := ⟨S.sup id, isCompactElement_finsetSup S id fun q hq =>
            (hT q (hS' hq)).compact⟩
          have e : c = hD.copK k ⊔ c' := Subtype.ext (by
            rw [hc, Finset.sup_insert, ← hkp]
            rfl)
          rw [e]
          refine supl ⟨(hk k).1 (hkp.trans_le (le_trans ?_ h)), ih hS' c' rfl⟩
          exact hTa ▸ Finset.le_sup (f := id) hpT
      exact key T subset_rfl a hTa.symm
    · intro h
      rw [← hTa]
      refine Finset.sup_le fun p hp => ?_
      obtain ⟨k, rfl⟩ := hD.exists_cop (hT p hp)
      exact (hk k).2 (anti (show hD.cop k ≤ a.1 from hTa ▸ Finset.le_sup (f := id) hp) h)
  · classical
    obtain ⟨T, hT, hfT⟩ := exists_funSpaceGen_le hD hE hU
    refine ⟨T.image fun q => (hD.copK q.1, q.2), ?_, ?_⟩
    · rw [Finset.inf_image]
      refine le_trans (le_of_eq (Finset.inf_congr rfl fun q _ => ?_)) hT
      exact hD.funOpen_cop q.1 q.2.1
    · rw [Finset.inf_image]
      refine sat_mono (le_of_eq (Finset.inf_congr rfl fun q _ => ?_)) hfT
      exact (hD.funOpen_cop q.1 q.2.1).symm

/-- Theorem 10.6.7: the compact coprimes of the function space are the meets
`⋀ {[p, h(p)] : p ∈ M}`, where `M` is a finite set of compact coprimes whose points are MUB-closed,
and `h` is monotone on `M` with compact coprime values. The coprimes are given here by the
corresponding compact points. -/
theorem IsStronglyAlgebraic.isCompletelyCoprime_funSpace_iff (hD : D.IsStronglyAlgebraic)
    (hE : E.IsSpectralAlgebraic) {U : (TopSystem.funSpace D E).Ω} : IsCompletelyCoprime U ↔
      ∃ (M : Finset (Compacts D.pt)) (h : Compacts D.pt → Compacts E.pt),
        IsMubClosed (Subtype.val '' (M : Set (Compacts D.pt))) ∧ MonotoneOn h M ∧
          (M.inf fun m => hD.toIsSpectralAlgebraic.funOpen (hD.toIsSpectralAlgebraic.copK m)
            (hE.cop (h m))) = U := by
  classical
  have hD' := hD.toIsSpectralAlgebraic
  have hF := hD.isSpectralAlgebraic_funSpace hE
  have hs := isSpatial_funSpace (D := D) (E := E)
  let _ := hD'.localic.specPartialOrder
  let _ := hE.localic.specPartialOrder
  have key (M : Finset (Compacts D.pt)) (h : Compacts D.pt → Compacts E.pt) (f : Hom D E) :
      (TopSystem.funSpace D E).sat f (M.inf fun m => hD'.funOpen (hD'.copK m) (hE.cop (h m))) ↔
        ∀ m ∈ M, (h m).1 ≤ f.pt m.1 :=
    sat_inf_iff.trans (forall₂_congr fun m _ => hD'.sat_funOpen.trans
      (hD'.cop_le_iff.trans ((f.sat_iff _ _).trans hE.sat_cop)))
  constructor
  · intro hU
    obtain ⟨⟨k, hk⟩, rfl⟩ := hF.exists_cop hU
    obtain ⟨M, hM⟩ := (isCompactElement_funSpace_iff hD' hE hD.finite_mubClosure).1 hk
    have hc (x : D.pt) : IsCompactElement (Hom.pt k x) := by
      obtain ⟨m, hm, _, e⟩ := hM.attained x
      exact (show Hom.pt k x = Hom.pt k m from e) ▸ hM.compact m hm
    have hMf : (Subtype.val ⁻¹' M : Set (Compacts D.pt)).Finite :=
      hM.finite.preimage Subtype.val_injective.injOn
    refine ⟨hMf.toFinset, fun m => ⟨Hom.pt k m.1, hc m.1⟩, ?_, fun m _ n _ h => Hom.map_spec k h,
      hs.ext fun f => (key _ _ f).trans (Iff.trans ?_ hF.sat_cop.symm)⟩
    · rw [hMf.coe_toFinset]
      have : Subtype.val '' (Subtype.val ⁻¹' M : Set (Compacts D.pt)) = M :=
        Set.image_preimage_eq_of_subset fun m hm => ⟨⟨m, hM.closed.compact m hm⟩, rfl⟩
      exact this.symm ▸ hM.closed
    · refine Iff.trans ?_ (hM.le_iff.symm.trans (funSpaceIso hD' hE).le_iff_le)
      exact ⟨fun h m hm => h ⟨m, hM.closed.compact m hm⟩ (hMf.mem_toFinset.2 hm),
        fun h m hm => h m.1 (hMf.mem_toFinset.1 hm)⟩
  · rintro ⟨M, h, hM, hmono, rfl⟩
    choose d hd _ using hD'.isAlgebraicDcpo_pt.nonempty
    let h' : D.pt → E.pt := fun x =>
      if hx : IsCompactElement x then (h ⟨x, hx⟩).1 else (h ⟨d x, hd x⟩).1
    have hh' (k : Compacts D.pt) : h' k.1 = (h k).1 := dite_eq_left k.2
    obtain ⟨k, hk, hkh⟩ := exists_isStepOn hD'.isCoherentAlgebraic hM (M.finite_toSet.image _)
      (h := h') (by
        rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ hmn
        rw [hh', hh']
        exact hmono hm hn hmn) (by
        rintro _ ⟨m, _, rfl⟩
        rw [hh']
        exact (h m).2)
    refine hs.isCompletelyCoprime (x := (funSpaceIso hD' hE).symm k) fun f => (key _ _ f).trans ?_
    refine Iff.trans ?_ (funSpaceIso hD' hE).symm_apply_le.symm
    rw [hk.le_iff, Set.forall_mem_image]
    refine forall₂_congr fun m hm => ?_
    rw [hkh _ ⟨m, hm, rfl⟩, hh']
    exact Iff.rfl

end FunSpace

end TopSystem

end TopologyViaLogic
