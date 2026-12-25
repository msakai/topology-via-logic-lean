module

public import TopologyViaLogic.Chapter10.Lifting

/-!
# Section 10.3: products of spectral algebraic locales
-/

@[expose] public section

open Order

universe u v u₁ v₁

namespace TopologyViaLogic.TopSystem

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

/-- Satisfaction in a product, in terms of basic opens. -/
theorem prod_sat_iff {x : D.pt} {y : E.pt} {U : (prod D E).Ω} :
    (prod D E).sat (x, y) U ↔ ∃ a b, tmul a b ≤ U ∧ D.sat x a ∧ E.sat y b := by
  have h := prod_sat_iSup x y (fun p : {p : D.Ω × E.Ω // tmul p.1 p.2 ≤ U} => p.1.1) fun p => p.1.2
  have hU : (⨆ p : {p : D.Ω × E.Ω // tmul p.1 p.2 ≤ U}, tmul p.1.1 p.1.2 : Tensor D.Ω E.Ω) = U :=
    iSup_tmul_le U
  rw [hU] at h
  exact h.trans ⟨fun ⟨p, hp⟩ => ⟨_, _, p.2, hp⟩, fun ⟨a, b, hab, h⟩ => ⟨⟨(a, b), hab⟩, h⟩⟩

/-- The specialization order of a product is componentwise. -/
theorem spec_prod_iff {p q : D.pt × E.pt} :
    (prod D E).Spec p q ↔ D.Spec p.1 q.1 ∧ E.Spec p.2 q.2 := by
  constructor
  · refine fun h => ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact ((prod_sat_tmul _ _ a ⊤).1 (h _ ((prod_sat_tmul _ _ a ⊤).2 ⟨ha, sat_top⟩))).1
    · exact ((prod_sat_tmul _ _ ⊤ b).1 (h _ ((prod_sat_tmul _ _ ⊤ b).2 ⟨sat_top, hb⟩))).2
  · rintro ⟨h1, h2⟩ U hU
    obtain ⟨a, b, hab, ha, hb⟩ := prod_sat_iff.1 hU
    exact prod_sat_iff.2 ⟨a, b, hab, h1 a ha, h2 b hb⟩

/-- If `p` and `q` are compact coprimes then so is `p ⊗ q`. -/
theorem isCompletelyCoprime_tmul (hD : D.IsLocalic) (hE : E.IsLocalic) {p : D.Ω} {q : E.Ω}
    (hp : IsCompletelyCoprime p) (hq : IsCompletelyCoprime q) :
    IsCompletelyCoprime (tmul p q : (prod D E).Ω) := by
  intro S hS
  have : (prod D E).sat (hD.coprimePoint hp, hE.coprimePoint hq) (tmul p q) :=
    (prod_sat_tmul _ _ p q).2 ⟨(hD.sat_coprimePoint hp).2 le_rfl, (hE.sat_coprimePoint hq).2 le_rfl⟩
  obtain ⟨s, hs, h⟩ := (sat_sSup (D := prod D E) S).1 (sat_mono hS this)
  obtain ⟨a, b, hab, ha, hb⟩ := prod_sat_iff.1 h
  exact ⟨s, hs, (tmul_mono ((hD.sat_coprimePoint hp).1 ha) ((hE.sat_coprimePoint hq).1 hb)).trans
    hab⟩

theorem tmul_finsetSup (S : Finset D.Ω) (T : Finset E.Ω) :
    tmul (S.sup id) (T.sup id) = (S ×ˢ T).sup fun p => tmul p.1 p.2 := by
  have h1 (b : E.Ω) : tmul (S.sup id) b = S.sup fun a => tmul a b := by
    rw [Finset.sup_id_eq_sSup, sSup_tmul, Finset.sup_eq_iSup]
    rfl
  have h2 (a : D.Ω) : tmul a (T.sup id) = T.sup fun b => tmul a b := by
    rw [Finset.sup_id_eq_sSup, tmul_sSup, Finset.sup_eq_iSup]
    rfl
  rw [Finset.sup_product_left, h1]
  exact Finset.sup_congr rfl fun a _ => h2 a

theorem exists_coprimes_tmul (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic) {a : D.Ω}
    {b : E.Ω} (ha : IsCompactElement a) (hb : IsCompactElement b) :
    ∃ T : Finset (prod D E).Ω, (∀ r ∈ T, IsCompletelyCoprime r) ∧
      T.sup id = (tmul a b : (prod D E).Ω) := by
  classical
  obtain ⟨S, hS, rfl⟩ := hD.exists_coprimes a ha
  obtain ⟨T, hT, rfl⟩ := hE.exists_coprimes b hb
  refine ⟨(S ×ˢ T).image fun p => (tmul p.1 p.2 : (prod D E).Ω), fun r hr => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact isCompletelyCoprime_tmul hD.localic hE.localic (hS _ h1) (hT _ h2)
  · exact (Finset.sup_image (α := (prod D E).Ω) _ _ _).trans (tmul_finsetSup S T).symm

/-- In the product of spectral algebraic locales, every open is a join of opens `p ⊗ q` with `p`
and `q` compact coprimes. -/
theorem prod_sSup_coprimes (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)
    (U : (prod D E).Ω) : sSup {r | (∃ p q, IsCompletelyCoprime p ∧ IsCompletelyCoprime q ∧
      (tmul p q : (prod D E).Ω) = r) ∧ r ≤ U} = U := by
  refine le_antisymm (sSup_le fun _ h => h.2) ?_
  have hU : (⨆ p : {p : D.Ω × E.Ω // tmul p.1 p.2 ≤ U}, tmul p.1.1 p.1.2 : Tensor D.Ω E.Ω) = U :=
    iSup_tmul_le U
  conv_lhs => rw [← hU]
  refine iSup_le ?_
  rintro ⟨⟨a, b⟩, hab⟩
  change tmul a b ≤ U at hab
  change tmul a b ≤ _
  conv_lhs => rw [← hD.sSup_coprimes a, sSup_tmul]
  refine iSup₂_le fun p hp => ?_
  rw [← hE.sSup_coprimes b, tmul_sSup]
  refine iSup₂_le fun q hq => le_sSup ⟨⟨p, q, hp.1, hq.1, rfl⟩, ?_⟩
  exact (tmul_mono hp.2 hq.2).trans hab

/-- Theorem 10.3.1: the product of spectral algebraic locales is spectral algebraic. -/
theorem IsSpectralAlgebraic.prod (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic) :
    (TopSystem.prod D E).IsSpectralAlgebraic := by
  have := hD.coherent
  have := hE.coherent
  have hp (p : D.Ω) (q : E.Ω) (hp : IsCompletelyCoprime p) (hq : IsCompletelyCoprime q) :=
    isCompletelyCoprime_tmul hD.localic hE.localic hp hq
  refine isSpectralAlgebraic_of_coprimes (hD.localic.prod hE.localic) (fun U => ?_) ?_ ?_
  · refine le_antisymm (sSup_le fun _ h => h.2) ?_
    conv_lhs => rw [← prod_sSup_coprimes hD hE U]
    refine sSup_le_sSup ?_
    rintro _ ⟨⟨p, q, h1, h2, rfl⟩, h⟩
    exact ⟨hp p q h1 h2, h⟩
  · obtain ⟨T, hT, h⟩ := exists_coprimes_tmul hD hE (hD.coherent.top_compact)
      (hE.coherent.top_compact)
    exact ⟨T, hT, h.trans tmul_top_top⟩
  · intro r s hr hs
    obtain ⟨_, ⟨⟨p, q, h1, h2, rfl⟩, h3⟩, h4⟩ := hr _ (prod_sSup_coprimes hD hE r).ge
    obtain rfl := h3.antisymm h4
    obtain ⟨_, ⟨⟨p', q', h1', h2', rfl⟩, h3'⟩, h4'⟩ := hs _ (prod_sSup_coprimes hD hE s).ge
    obtain rfl := h3'.antisymm h4'
    obtain ⟨T, hT, h⟩ := exists_coprimes_tmul hD hE
      (IsCoherentFrame.inf_compact _ _ h1.compact h1'.compact)
      (IsCoherentFrame.inf_compact _ _ h2.compact h2'.compact)
    exact ⟨T, hT, h.trans (tmul_inf_tmul p p' q q').symm⟩

/-- Theorem 10.3.1: the compact coprimes of the product are the opens `p ⊗ q` with `p` and `q`
compact coprimes. -/
theorem isCompletelyCoprime_prod_iff (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)
    {U : (TopSystem.prod D E).Ω} : IsCompletelyCoprime U ↔
      ∃ p q, IsCompletelyCoprime p ∧ IsCompletelyCoprime q ∧ (tmul p q : (prod D E).Ω) = U := by
  constructor
  · intro h
    obtain ⟨_, ⟨⟨p, q, h1, h2, rfl⟩, h3⟩, h4⟩ := h _ (prod_sSup_coprimes hD hE U).ge
    exact ⟨p, q, h1, h2, h3.antisymm h4⟩
  · rintro ⟨p, q, h1, h2, rfl⟩
    exact isCompletelyCoprime_tmul hD.localic hE.localic h1 h2

section Presentation

variable (D E) in
/-- The relations of Theorem 10.3.1. The generators are the `a ⊗ true` and `true ⊗ b` for compact
`a` and `b`. -/
inductive ProdRel [IsCoherentFrame D.Ω] [IsCoherentFrame E.Ω] :
    FreeFrame (Compacts D.Ω ⊕ Compacts E.Ω) → FreeFrame (Compacts D.Ω ⊕ Compacts E.Ω) → Prop
  | left {a b} (h : SublatticeRel (Sum.inl : Compacts D.Ω → _) a b) : ProdRel a b
  | right {a b} (h : SublatticeRel (Sum.inr : Compacts E.Ω → _) a b) : ProdRel a b
  | top_left : ProdRel ⊤ (.of (.inl ⊤))
  | top_right : ProdRel ⊤ (.of (.inr ⊤))

/-- Theorem 10.3.1: the presentation of the product of two spectral locales. -/
theorem isPresentedBy_prod (hD : D.IsSpectral) (hE : E.IsSpectral) :
    haveI := hD.coherent
    haveI := hE.coherent
    IsPresentedBy (ProdRel D E)
      (Sum.elim (fun a => (tmul a.1 ⊤ : (prod D E).Ω)) fun b => (tmul ⊤ b.1 : (prod D E).Ω)) := by
  classical
  have := hD.coherent
  have := hE.coherent
  have hs : (prod D E).IsSpatial := hD.isSpatial.prod hE.isSpatial hD.isLocallyCompact
  have hl (x : D.pt) (y : E.pt) (a : D.Ω) : (prod D E).sat (x, y) (tmul a ⊤) ↔ D.sat x a :=
    (prod_sat_tmul x y a ⊤).trans (and_iff_left sat_top)
  have hr (x : D.pt) (y : E.pt) (b : E.Ω) : (prod D E).sat (x, y) (tmul ⊤ b) ↔ E.sat y b :=
    (prod_sat_tmul x y ⊤ b).trans (and_iff_right sat_top)
  refine isPresentedBy_of_points ?_ (hs.validates ?_) ?_ fun U => hs.exists_eq_sSup ?_
  · rintro _ _ (h | h | _ | _)
    exacts [isCoherentRel_sublatticeRel _ _ h, isCoherentRel_sublatticeRel _ _ h, ⟨.top, .of _⟩,
      ⟨.top, .of _⟩]
  · rintro ⟨x, y⟩ _ _ (h | h | _ | _)
    · exact sat_validates (ι := Sum.inl) (x := x) (fun k => hl x y k.1) _ _ h
    · exact sat_validates (ι := Sum.inr) (x := y) (fun k => hr x y k.1) _ _ h
    · rw [FreeFrame.lift_of]
      exact fun _ => (hl x y ⊤).2 sat_top
    · rw [FreeFrame.lift_of]
      exact fun _ => (hr x y ⊤).2 sat_top
  · intro φ hφ
    have h1 := hφ _ _ .top_left
    have h2 := hφ _ _ .top_right
    rw [FreeFrame.lift_of, map_top] at h1 h2
    obtain ⟨x, hx⟩ := hD.localic.exists_pt_of_validates (ι := Sum.inl)
      (fun a b h => hφ a b (.left h)) (h1 trivial)
    obtain ⟨y, hy⟩ := hE.localic.exists_pt_of_validates (ι := Sum.inr)
      (fun a b h => hφ a b (.right h)) (h2 trivial)
    refine ⟨(x, y), ?_⟩
    rintro (a | b)
    exacts [(hl x y a.1).trans (hx a), (hr x y b.1).trans (hy b)]
  · rintro ⟨x, y⟩ hU
    obtain ⟨a, b, hab, ha, hb⟩ := prod_sat_iff.1 hU
    obtain ⟨k, hk, hka, hxk⟩ := sat_iff_exists_compact.1 ha
    obtain ⟨l, hl', hlb, hyl⟩ := sat_iff_exists_compact.1 hb
    refine exists_inf_of_pair (.inl ⟨k, hk⟩) (.inr ⟨l, hl'⟩) ?_ ((hl x y k).2 hxk)
      ((hr x y l).2 hyl)
    · refine le_trans (le_of_eq ?_) ((tmul_mono hka hlb).trans hab)
      exact (tmul_inf_tmul k ⊤ ⊤ l).trans (by rw [inf_top_eq, top_inf_eq])

end Presentation

/-- Proposition 10.3.2: the product of systems with bottoms has a bottom. -/
theorem IsBottom.prod {x : D.pt} {y : E.pt} (hx : D.IsBottom x) (hy : E.IsBottom y) :
    (TopSystem.prod D E).IsBottom (x, y) := fun U => by
  refine ⟨fun h => ?_, fun h => h ▸ sat_top⟩
  obtain ⟨a, b, hab, ha, hb⟩ := prod_sat_iff.1 h
  rw [(hx a).1 ha, (hy b).1 hb] at hab
  exact top_le_iff.1 (tmul_top_top.ge.trans hab)

end TopologyViaLogic.TopSystem
