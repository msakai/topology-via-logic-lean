module

public import TopologyViaLogic.Chapter10.RecursiveDomains

/-!
# Chapter 10: the domain constructions preserve second countability

The remark at the end of Section 9.4, for the constructions of Chapter 10. Lifting, products and
sums preserve second countability for arbitrary systems. For function spaces it follows from the
presentation: a frame presented by countably many generators has a countable basis. Countable limits
and bilimits are in `InverseLimit.lean` and `SFP.lean`; here we apply the latter to the solutions of
domain equations. The power domains are in `TopologyViaLogic.Chapter11.Countability`.
-/

@[expose] public section

open Order

universe u v u₁ v₁

namespace TopologyViaLogic.TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

/-- Lifting preserves second countability. -/
theorem IsSecondCountable.lift (hD : D.IsSecondCountable) :
    (TopSystem.lift D).IsSecondCountable := by
  obtain ⟨B, hB, h⟩ := isSecondCountable_iff_le.1 hD
  refine isSecondCountable_iff_le.2 ⟨insert ⊤ (liftOpen '' B), (hB.image _).insert _,
    fun U V hUV => ?_⟩
  obtain rfl | ⟨a, rfl⟩ := eq_top_or_liftOpen U
  · exact hUV ⊤ (Set.mem_insert _ _) le_rfl
  · refine (liftOpen_adjoint a V).2 (h _ _ fun b hb hba => (liftOpen_adjoint b V).1 ?_)
    exact hUV _ (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩) (liftOpen_le_liftOpen.2 hba)

/-- Products preserve second countability. -/
theorem IsSecondCountable.prod (hD : D.IsSecondCountable) (hE : E.IsSecondCountable) :
    (TopSystem.prod D E).IsSecondCountable := by
  obtain ⟨B, hB, h⟩ := hD
  obtain ⟨C, hC, h'⟩ := hE
  refine isSecondCountable_iff_le.2 ⟨(fun p : D.Ω × E.Ω => (tmul p.1 p.2 : Tensor D.Ω E.Ω)) ''
    (B ×ˢ C), (hB.prod hC).image _, fun (U V : Tensor D.Ω E.Ω) hUV => ?_⟩
  rw [← iSup_tmul_le U]
  refine iSup_le ?_
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨S, hS, rfl⟩ := h a
  obtain ⟨T, hT, rfl⟩ := h' b
  change tmul (sSup S) (sSup T) ≤ V
  rw [sSup_tmul]
  refine iSup₂_le fun s hs => ?_
  rw [tmul_sSup]
  exact iSup₂_le fun t ht => hUV _ ⟨(s, t), ⟨hS hs, hT ht⟩, rfl⟩
    ((tmul_mono (le_sSup hs) (le_sSup ht)).trans hab)

/-- Disjoint sums preserve second countability. -/
theorem IsSecondCountable.add (hD : D.IsSecondCountable) (hE : E.IsSecondCountable) :
    (TopSystem.add D E).IsSecondCountable := by
  obtain ⟨B, hB, h⟩ := isSecondCountable_iff_le.1 hD
  obtain ⟨C, hC, h'⟩ := isSecondCountable_iff_le.1 hE
  refine isSecondCountable_iff_le.2 ⟨(fun b => ((b, ⊥) : D.Ω × E.Ω)) '' B ∪
    (fun c => ((⊥, c) : D.Ω × E.Ω)) '' C, (hB.image _).union (hC.image _),
    fun (U V : D.Ω × E.Ω) hUV => ⟨h _ _ fun b hb hbU => ?_, h' _ _ fun c hc hcU => ?_⟩⟩
  · exact (add_inl_adjoint b V).1 (hUV _ (.inl ⟨b, hb, rfl⟩) ((add_inl_adjoint b U).2 hbU))
  · exact (add_inr_adjoint c V).1 (hUV _ (.inr ⟨c, hc, rfl⟩) ((add_inr_adjoint c U).2 hcU))

/-- Separated sums preserve second countability. -/
theorem IsSecondCountable.sepSum (hD : D.IsSecondCountable) (hE : E.IsSecondCountable) :
    (TopSystem.sepSum D E).IsSecondCountable := (hD.add hE).lift

/-- Coalesced sums preserve second countability. -/
theorem IsSecondCountable.coal {x₀ : D.pt} {y₀ : E.pt} (hx₀ : D.IsBottom x₀) (hy₀ : E.IsBottom y₀)
    (hD : D.IsSecondCountable) (hE : E.IsSecondCountable) :
    (TopSystem.coal hx₀ hy₀).IsSecondCountable := by
  obtain ⟨B, hB, h⟩ := isSecondCountable_iff_le.1 hD
  obtain ⟨C, hC, h'⟩ := isSecondCountable_iff_le.1 hE
  refine isSecondCountable_iff_le.2 ⟨coalInl hx₀ hy₀ '' B ∪ coalInr hx₀ hy₀ '' C,
    (hB.image _).union (hC.image _), fun U V hUV => ?_⟩
  have h1 : U.1.1 ≤ V.1.1 := h _ _ fun b hb hbU => (coalInl_adjoint hx₀ hy₀ b V).1
    (hUV _ (.inl ⟨b, hb, rfl⟩) ((coalInl_adjoint hx₀ hy₀ b U).2 hbU))
  have h2 : U.1.2 ≤ V.1.2 := h' _ _ fun c hc hcU => (coalInr_adjoint hx₀ hy₀ c V).1
    (hUV _ (.inr ⟨c, hc, rfl⟩) ((coalInr_adjoint hx₀ hy₀ c U).2 hcU))
  exact (show U.1 ≤ V.1 from ⟨h1, h2⟩)

/-- Function spaces of spectral algebraic locales preserve second countability. -/
theorem IsSecondCountable.funSpace (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)
    (hD' : D.IsSecondCountable) (hE' : E.IsSecondCountable) :
    (TopSystem.funSpace D E).IsSecondCountable := by
  have := hE.coherent
  have := (hD.isSecondCountable_iff.1 hD').2
  have := hE.toIsSpectral.isSecondCountable_iff.1 hE'
  exact (isPresentedBy_funSpace hD hE).isSecondCountable

end TopologyViaLogic.TopSystem

namespace TopologyViaLogic.DomainFunctor

open TopSystem

variable {F : DomainFunctor.{u}}

variable (F) in
/-- If `F` preserves second countability, then the iterates `Fⁿ(1)` are second countable. -/
theorem isSecondCountable_iter
    (hF : ∀ {D : TopSystem.{u, u}}, D.IsSecondCountable → (F.obj D).IsSecondCountable) (n : ℕ) :
    (F.iter n).IsSecondCountable := by
  induction n with
  | zero =>
    have := finite_pointLocale.{u}
    exact isSecondCountable_of_finite (D := pointLocale)
  | succ n ih => exact hF ih

/-- If `F` preserves second countability, then so does the solution of `D ≅ F(D)` that is given by
the bilimit of the iterates (Exercise 15). -/
theorem isSecondCountable_of_isBilimit {y : (F.obj pointLocale).pt}
    {hy : (F.obj pointLocale).IsBottom y} {L : TopSystem.{u, u}} {j : ∀ n, Hom (F.iter n) L}
    {q : ∀ n, Hom L (F.iter n)} (hL : IsBilimit (system hy) j q)
    (hF : ∀ {D : TopSystem.{u, u}}, D.IsSecondCountable → (F.obj D).IsSecondCountable) :
    L.IsSecondCountable := hL.isSecondCountable (F.isSecondCountable_iter hF)

end TopologyViaLogic.DomainFunctor
