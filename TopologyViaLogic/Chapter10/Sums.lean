module

public import TopologyViaLogic.Chapter10.Lifting

/-!
# Section 10.4: disjoint, separated and coalesced sums

For two summands it is convenient to have the disjoint sum with opens `ΩD × ΩE`, rather than the
sum of a family from Section 6.3; `existsUnique_addDesc` is its universal property.
-/

@[expose] public section

open Order

universe u v u₁ v₁ u₂ v₂

namespace TopologyViaLogic.TopSystem

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

section Disjoint

/-- The disjoint sum `D + E` of two systems. -/
def add (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) : TopSystem.{max u u₁, max v v₁} where
  pt := D.pt ⊕ E.pt
  Ω := D.Ω × E.Ω
  sat
    | .inl x => (D.sat x).comp (fstFrameHom _ _)
    | .inr y => (E.sat y).comp (sndFrameHom _ _)

/-- The first injection. -/
def addInl (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) : Hom D (add D E) where
  pt := .inl
  Ω := fstFrameHom _ _
  sat_iff _ _ := Iff.rfl

/-- The second injection. -/
def addInr (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) : Hom E (add D E) where
  pt := .inr
  Ω := sndFrameHom _ _
  sat_iff _ _ := Iff.rfl

/-- The map out of a disjoint sum given by two maps. -/
def addDesc {F : TopSystem.{u₂, v₂}} (f : Hom D F) (g : Hom E F) : Hom (add D E) F where
  pt := Sum.elim f.pt g.pt
  Ω :=
    { toFun := fun b => (f.Ω b, g.Ω b)
      map_top' := Prod.ext (map_top f.Ω) (map_top g.Ω)
      map_inf' := fun _ _ => Prod.ext (map_inf f.Ω _ _) (map_inf g.Ω _ _)
      map_sSup' := fun S => Prod.ext
        ((map_sSup f.Ω S).trans (by change _ = sSup (Prod.fst '' (_ '' S)); rw [Set.image_image]))
        ((map_sSup g.Ω S).trans (by change _ = sSup (Prod.snd '' (_ '' S)); rw [Set.image_image])) }
  sat_iff
    | .inl x, b => f.sat_iff x b
    | .inr y, b => g.sat_iff y b

/-- The disjoint sum is a sum in the sense of Section 6.3. -/
theorem existsUnique_addDesc {F : TopSystem.{u₂, v₂}} (f : Hom D F) (g : Hom E F) :
    ∃! h : Hom (add D E) F, addInl D E ⨾ h = f ∧ addInr D E ⨾ h = g := by
  refine ⟨addDesc f g, ⟨rfl, rfl⟩, ?_⟩
  rintro h ⟨rfl, rfl⟩
  exact Hom.ext (funext fun x => by cases x <;> rfl) rfl

theorem add_inl_adjoint (a : D.Ω) (U : D.Ω × E.Ω) :
    (a, (⊥ : E.Ω)) ≤ U ↔ a ≤ fstFrameHom D.Ω E.Ω U :=
  ⟨fun h => h.1, fun h => ⟨h, bot_le⟩⟩

theorem add_inr_adjoint (b : E.Ω) (U : D.Ω × E.Ω) :
    ((⊥ : D.Ω), b) ≤ U ↔ b ≤ sndFrameHom D.Ω E.Ω U :=
  ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩

theorem spec_add_inl_iff {x x' : D.pt} :
    (add D E).Spec (.inl x) (.inl x') ↔ D.Spec x x' :=
  ⟨fun h a ha => h (a, ⊥) ha, fun h U hU => h U.1 hU⟩

theorem spec_add_inr_iff {y y' : E.pt} :
    (add D E).Spec (.inr y) (.inr y') ↔ E.Spec y y' :=
  ⟨fun h b hb => h (⊥, b) hb, fun h U hU => h U.2 hU⟩

/-- Points of different summands are incomparable. -/
theorem not_spec_add_inl_inr {x : D.pt} {y : E.pt} : ¬ (add D E).Spec (.inl x) (.inr y) :=
  fun h => not_sat_bot (D := E) (h (⊤, ⊥) (sat_top (D := D)))

theorem not_spec_add_inr_inl {x : D.pt} {y : E.pt} : ¬ (add D E).Spec (.inr y) (.inl x) :=
  fun h => not_sat_bot (D := D) (h (⊥, ⊤) (sat_top (D := E)))

theorem IsSpatial.add (hD : D.IsSpatial) (hE : E.IsSpatial) : (TopSystem.add D E).IsSpatial :=
  isSpatial_of_le fun U V h =>
    have h1 : U.1 ≤ V.1 := hD.le_of_forall_sat fun x hx => h (.inl x) hx
    have h2 : U.2 ≤ V.2 := hE.le_of_forall_sat fun y hy => h (.inr y) hy
    show (U : D.Ω × E.Ω) ≤ V from ⟨h1, h2⟩

theorem IsLocalic.add (hD : D.IsLocalic) (hE : E.IsLocalic) :
    (TopSystem.add D E).IsLocalic := by
  rw [isLocalic_iff_bijective] at hD hE ⊢
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg _ (hD.1 (DFunLike.ext _ _ fun a => DFunLike.congr_fun h (a, ⊥)))
    · have := DFunLike.congr_fun h ((⊤, ⊥) : D.Ω × E.Ω)
      exact (not_sat_bot ((iff_of_eq this).1 (sat_top (D := D) (x := x)))).elim
    · have := DFunLike.congr_fun h ((⊤, ⊥) : D.Ω × E.Ω)
      exact (not_sat_bot ((iff_of_eq this).2 (sat_top (D := D) (x := y)))).elim
    · exact congrArg _ (hE.1 (DFunLike.ext _ _ fun a => DFunLike.congr_fun h (⊥, a)))
  · intro φ
    let φ : FrameHom (D.Ω × E.Ω) Prop := φ
    have hcov : φ (⊤, ⊥) ∨ φ (⊥, ⊤) := by
      have h : φ ((⊤, ⊥) ⊔ (⊥, ⊤)) := by
        rw [Prod.mk_sup_mk, sup_bot_eq, bot_sup_eq]
        exact (iff_of_eq (map_top φ)).2 trivial
      rwa [map_sup] at h
    rcases hcov with h | h
    · obtain ⟨x, hx⟩ := hD.2
        { toFun := fun a => φ (a, ⊥)
          map_top' := eq_true h
          map_inf' := fun a b => by rw [← map_inf, Prod.mk_inf_mk, inf_idem]
          map_sSup' := fun S => by
            rw [sSup_of_adjoint add_inl_adjoint, map_sSup, Set.image_image] }
      refine ⟨.inl x, DFunLike.ext _ _ fun U => ?_⟩
      have h1 : D.sat x U.1 = φ (U.1, ⊥) := DFunLike.congr_fun hx U.1
      have h2 : ((U.1, ⊥) : D.Ω × E.Ω) = (U.1, U.2) ⊓ (⊤, ⊥) := by simp
      refine h1.trans ?_
      rw [h2, map_inf]
      exact propext (and_iff_left h)
    · obtain ⟨x, hx⟩ := hE.2
        { toFun := fun a => φ (⊥, a)
          map_top' := eq_true h
          map_inf' := fun a b => by rw [← map_inf, Prod.mk_inf_mk, inf_idem]
          map_sSup' := fun S => by
            rw [sSup_of_adjoint add_inr_adjoint, map_sSup, Set.image_image] }
      refine ⟨.inr x, DFunLike.ext _ _ fun U => ?_⟩
      have h1 : E.sat x U.2 = φ (⊥, U.2) := DFunLike.congr_fun hx U.2
      have h2 : ((⊥, U.2) : D.Ω × E.Ω) = (U.1, U.2) ⊓ (⊥, ⊤) := by simp
      refine h1.trans ?_
      rw [h2, map_inf]
      exact propext (and_iff_left h)

/-- In the disjoint sum every open is a join of opens `(p, false)` and `(false, q)` with `p` and
`q` compact coprimes. -/
theorem add_sSup_coprimes (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)
    (U : (add D E).Ω) : sSup {r : (add D E).Ω | ((∃ p, IsCompletelyCoprime p ∧ (p, ⊥) = r) ∨
      ∃ q, IsCompletelyCoprime q ∧ (⊥, q) = r) ∧ r ≤ U} = U := by
  refine le_antisymm (sSup_le fun _ h => h.2) ⟨?_, ?_⟩
  · conv_lhs => rw [← hD.sSup_coprimes U.1]
    refine sSup_le fun p hp => ?_
    have h : ((p, ⊥) : D.Ω × E.Ω) ≤ U := ⟨hp.2, bot_le⟩
    exact (le_sSup (show ((p, ⊥) : D.Ω × E.Ω) ∈ {r : D.Ω × E.Ω | _ ∧ r ≤ U} from
      ⟨.inl ⟨p, hp.1, rfl⟩, h⟩)).1
  · conv_lhs => rw [← hE.sSup_coprimes U.2]
    refine sSup_le fun p hp => ?_
    have h : ((⊥, p) : D.Ω × E.Ω) ≤ U := ⟨bot_le, hp.2⟩
    exact (le_sSup (show ((⊥, p) : D.Ω × E.Ω) ∈ {r : D.Ω × E.Ω | _ ∧ r ≤ U} from
      ⟨.inr ⟨p, hp.1, rfl⟩, h⟩)).2

/-- Theorem 10.4.1: the disjoint sum of spectral algebraic locales is spectral algebraic. -/
theorem IsSpectralAlgebraic.add (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic) :
    (TopSystem.add D E).IsSpectralAlgebraic := by
  classical
  have := hD.coherent
  have := hE.coherent
  have hl {p : D.Ω} (hp : IsCompletelyCoprime p) :
      IsCompletelyCoprime ((p, ⊥) : (TopSystem.add D E).Ω) := hp.of_adjoint add_inl_adjoint
  have hr {q : E.Ω} (hq : IsCompletelyCoprime q) :
      IsCompletelyCoprime ((⊥, q) : (TopSystem.add D E).Ω) := hq.of_adjoint add_inr_adjoint
  have hl' {a : D.Ω} (ha : IsCompactElement a) : ∃ T : Finset (TopSystem.add D E).Ω,
      (∀ p ∈ T, IsCompletelyCoprime p) ∧ T.sup id = ((a, ⊥) : (TopSystem.add D E).Ω) := by
    obtain ⟨T, hT, h⟩ := exists_coprimes_of_adjoint (add_inl_adjoint (D := D) (E := E))
      (hD.exists_coprimes a ha)
    exact ⟨T, fun p hp => let ⟨q, hq, h⟩ := hT p hp; h ▸ hl hq, h⟩
  have hr' {a : E.Ω} (ha : IsCompactElement a) : ∃ T : Finset (TopSystem.add D E).Ω,
      (∀ p ∈ T, IsCompletelyCoprime p) ∧ T.sup id = ((⊥, a) : (TopSystem.add D E).Ω) := by
    obtain ⟨T, hT, h⟩ := exists_coprimes_of_adjoint (add_inr_adjoint (D := D) (E := E))
      (hE.exists_coprimes a ha)
    exact ⟨T, fun p hp => let ⟨q, hq, h⟩ := hT p hp; h ▸ hr hq, h⟩
  refine isSpectralAlgebraic_of_coprimes (hD.localic.add hE.localic) (fun U => ?_) ?_ ?_
  · refine le_antisymm (sSup_le fun _ h => h.2) ?_
    conv_lhs => rw [← add_sSup_coprimes hD hE U]
    refine sSup_le_sSup ?_
    rintro _ ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, h⟩
    exacts [⟨hl hp, h⟩, ⟨hr hp, h⟩]
  · obtain ⟨S, hS, h⟩ := hl' (hD.coherent.top_compact)
    obtain ⟨T, hT, h'⟩ := hr' (hE.coherent.top_compact)
    refine ⟨S ∪ T, fun p hp => (Finset.mem_union.1 hp).elim (hS p) (hT p), ?_⟩
    rw [Finset.sup_union, h, h']
    exact Prod.ext (sup_bot_eq _) (bot_sup_eq _)
  · intro r s hr0 hs0
    obtain ⟨_, ⟨h1, h2⟩, h3⟩ := hr0 _ (add_sSup_coprimes hD hE r).ge
    obtain rfl := h2.antisymm h3
    obtain ⟨_, ⟨h1', h2'⟩, h3'⟩ := hs0 _ (add_sSup_coprimes hD hE s).ge
    obtain rfl := h2'.antisymm h3'
    rcases h1 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases h1' with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨T, hT, h⟩ := hl' (IsCoherentFrame.inf_compact _ _ hp.compact hq.compact)
      exact ⟨T, hT, h.trans (Prod.ext rfl (inf_idem _).symm)⟩
    · exact ⟨∅, by simp, (Prod.ext (inf_bot_eq _) (bot_inf_eq _)).symm⟩
    · exact ⟨∅, by simp, (Prod.ext (bot_inf_eq _) (inf_bot_eq _)).symm⟩
    · obtain ⟨T, hT, h⟩ := hr' (IsCoherentFrame.inf_compact _ _ hp.compact hq.compact)
      exact ⟨T, hT, h.trans (Prod.ext (inf_idem _).symm rfl)⟩

/-- Theorem 10.4.1: the compact coprimes of the disjoint sum. -/
theorem isCompletelyCoprime_add_iff (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)
    {U : (TopSystem.add D E).Ω} : IsCompletelyCoprime U ↔
      (∃ p, IsCompletelyCoprime p ∧ (p, ⊥) = U) ∨ ∃ q, IsCompletelyCoprime q ∧ (⊥, q) = U := by
  constructor
  · intro h
    obtain ⟨_, ⟨h1, h2⟩, h3⟩ := h _ (add_sSup_coprimes hD hE U).ge
    exact h2.antisymm h3 ▸ h1
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [hp.of_adjoint add_inl_adjoint, hp.of_adjoint add_inr_adjoint]

variable (D E) in
/-- The relations of Theorem 10.4.1. The generators are the `(a, false)` and `(false, b)`. -/
inductive AddRel [IsCoherentFrame D.Ω] [IsCoherentFrame E.Ω] :
    FreeFrame (Compacts D.Ω ⊕ Compacts E.Ω) → FreeFrame (Compacts D.Ω ⊕ Compacts E.Ω) → Prop
  | left {a b} (h : SublatticeRel (Sum.inl : Compacts D.Ω → _) a b) : AddRel a b
  | right {a b} (h : SublatticeRel (Sum.inr : Compacts E.Ω → _) a b) : AddRel a b
  | cover : AddRel ⊤ (.of (.inl ⊤) ⊔ .of (.inr ⊤))
  | disjoint : AddRel (.of (.inl ⊤) ⊓ .of (.inr ⊤)) ⊥

/-- Theorem 10.4.1: the presentation of the disjoint sum. -/
theorem isPresentedBy_add (hD : D.IsSpectral) (hE : E.IsSpectral) :
    haveI := hD.coherent
    haveI := hE.coherent
    IsPresentedBy (AddRel D E)
      (Sum.elim (fun a => ((a.1, ⊥) : (add D E).Ω)) fun b => ((⊥, b.1) : (add D E).Ω)) := by
  have := hD.coherent
  have := hE.coherent
  have hs : (add D E).IsSpatial := hD.isSpatial.add hE.isSpatial
  have hbD (x : D.pt) : ¬ D.sat x ⊥ := not_sat_bot
  have hbE (x : E.pt) : ¬ E.sat x ⊥ := not_sat_bot
  refine isPresentedBy_of_points ?_ (hs.validates ?_) ?_ fun U => hs.exists_eq_sSup ?_
  · rintro _ _ (h | h | _ | _)
    exacts [isCoherentRel_sublatticeRel _ _ h, isCoherentRel_sublatticeRel _ _ h,
      ⟨.top, .sup (.of _) (.of _)⟩, ⟨.inf (.of _) (.of _), .bot⟩]
  · rintro (x | y) _ _ (h | h | _ | _)
    · exact sat_validates (ι := Sum.inl) (x := x) (fun _ => Iff.rfl) _ _ h
    · refine validates_sublatticeRel_iff.2 ⟨?_, fun _ _ => ?_, fun _ _ => ?_⟩ _ _ h
      · exact eq_false (hbD x)
      · exact propext (iff_of_false (hbD x) fun h => hbD x h.1)
      · exact propext (iff_of_false (hbD x) fun h => h.elim (hbD x) (hbD x))
    · rw [map_sup, FreeFrame.lift_of, FreeFrame.lift_of]
      exact fun _ => .inl (sat_top (D := D))
    · rw [map_inf, FreeFrame.lift_of, FreeFrame.lift_of]
      exact fun h => (hbD x h.2).elim
    · refine validates_sublatticeRel_iff.2 ⟨?_, fun _ _ => ?_, fun _ _ => ?_⟩ _ _ h
      · exact eq_false (hbE y)
      · exact propext (iff_of_false (hbE y) fun h => hbE y h.1)
      · exact propext (iff_of_false (hbE y) fun h => h.elim (hbE y) (hbE y))
    · exact sat_validates (ι := Sum.inr) (x := y) (fun _ => Iff.rfl) _ _ h
    · rw [map_sup, FreeFrame.lift_of, FreeFrame.lift_of]
      exact fun _ => .inr (sat_top (D := E))
    · rw [map_inf, FreeFrame.lift_of, FreeFrame.lift_of]
      exact fun h => (hbE y h.1).elim
  · intro φ hφ
    have h1 := hφ _ _ .cover
    have h2 := hφ _ _ .disjoint
    rw [map_sup, map_top, FreeFrame.lift_of, FreeFrame.lift_of] at h1
    rw [map_inf, map_bot, FreeFrame.lift_of, FreeFrame.lift_of] at h2
    have hl : Validates (SublatticeRel (Sum.inl : Compacts D.Ω → Compacts D.Ω ⊕ Compacts E.Ω)) φ :=
      fun a b h => hφ a b (.left h)
    have hr : Validates (SublatticeRel (Sum.inr : Compacts E.Ω → Compacts D.Ω ⊕ Compacts E.Ω)) φ :=
      fun a b h => hφ a b (.right h)
    rcases h1 trivial with h | h
    · obtain ⟨x, hx⟩ := hD.localic.exists_pt_of_validates hl h
      refine ⟨.inl x, ?_⟩
      rintro (a | b)
      · exact hx a
      · refine iff_of_false (hbD x) fun hb => h2 ⟨h, ?_⟩
        have := hr _ _ (.mono b ⊤ le_top)
        rw [FreeFrame.lift_of, FreeFrame.lift_of] at this
        exact this hb
    · obtain ⟨y, hy⟩ := hE.localic.exists_pt_of_validates hr h
      refine ⟨.inr y, ?_⟩
      rintro (a | b)
      · refine iff_of_false (hbE y) fun hb => h2 ⟨?_, h⟩
        have := hl _ _ (.mono a ⊤ le_top)
        rw [FreeFrame.lift_of, FreeFrame.lift_of] at this
        exact this hb
      · exact hy b
  · rintro (x | y) hU
    · obtain ⟨k, hk, hka, hxk⟩ := sat_iff_exists_compact.1 (show D.sat x U.1 from hU)
      exact exists_inf_of_mem (.inl ⟨k, hk⟩) ((add_inl_adjoint k U).2 hka) hxk
    · obtain ⟨k, hk, hka, hxk⟩ := sat_iff_exists_compact.1 (show E.sat y U.2 from hU)
      exact exists_inf_of_mem (.inr ⟨k, hk⟩) ((add_inr_adjoint k U).2 hka) hxk

end Disjoint

section Separated

/-- The separated sum `(D + E)⊥`: the disjoint sum with a new bottom. -/
abbrev sepSum (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) :
    TopSystem.{max u u₁, max v v₁} := lift (add D E)

/-- The separated sum of spectral algebraic locales is spectral algebraic. -/
theorem IsSpectralAlgebraic.sepSum (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic) :
    (TopSystem.sepSum D E).IsSpectralAlgebraic := (hD.add hE).lift

end Separated

section Coalesced

/-- The opens of the coalesced sum: pairs `(a, b)` such that `a` contains the bottom of `D` iff `b`
contains that of `E`. Since the only open satisfied by a bottom is `true`, this is expressed without
mentioning the bottoms. -/
def coalOpens (D : TopSystem.{u, v}) (E : TopSystem.{u₁, v₁}) : Set (D.Ω × E.Ω) :=
  {p | p.1 = ⊤ ↔ p.2 = ⊤}

variable {x₀ : D.pt} {y₀ : E.pt} (hx₀ : D.IsBottom x₀) (hy₀ : E.IsBottom y₀)

theorem coalOpens_top : ⊤ ∈ coalOpens D E := iff_of_true rfl rfl

theorem coalOpens_inf : ∀ a ∈ coalOpens D E, ∀ b ∈ coalOpens D E, a ⊓ b ∈ coalOpens D E :=
  fun _ ha _ hb => inf_eq_top_iff.trans ((and_congr ha hb).trans inf_eq_top_iff.symm)

include hx₀ hy₀ in
theorem coalOpens_sSup : ∀ T ⊆ coalOpens D E, sSup T ∈ coalOpens D E := fun T hT => by
  change sSup (Prod.fst '' T) = ⊤ ↔ sSup (Prod.snd '' T) = ⊤
  rw [← hx₀, ← hy₀, sat_sSup, sat_sSup, Set.exists_mem_image, Set.exists_mem_image]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [hx₀, hy₀]
  exact hT hp

/-- The frame of opens of the coalesced sum. -/
@[instance_reducible]
def coalFrame : Frame (coalOpens D E) :=
  subFrame (coalOpens D E) coalOpens_top coalOpens_inf (coalOpens_sSup hx₀ hy₀)

/-- At a point with a bottom component, satisfaction depends only on the other component. -/
theorem coal_sat_iff {x : D.pt} {y : E.pt} {U : D.Ω × E.Ω} (hU : U ∈ coalOpens D E) :
    (D.IsBottom x → ((D.sat x U.1 ∨ E.sat y U.2) ↔ E.sat y U.2)) ∧
      (E.IsBottom y → ((D.sat x U.1 ∨ E.sat y U.2) ↔ D.sat x U.1)) := by
  constructor
  · refine fun hx => or_iff_right_of_imp fun h => ?_
    rw [hU.1 ((hx _).1 h)]
    exact sat_top
  · refine fun hy => or_iff_left_of_imp fun h => ?_
    rw [hU.2 ((hy _).1 h)]
    exact sat_top

/-- The coalesced sum `D ⊕ E` of two systems with bottoms. Its points are the pairs of points of
which at least one component is a bottom. -/
def coal : TopSystem.{max u u₁, max v v₁} :=
  letI := coalFrame hx₀ hy₀
  { pt := {p : D.pt × E.pt // D.IsBottom p.1 ∨ E.IsBottom p.2}
    Ω := coalOpens D E
    sat := fun p =>
      { toFun := fun U => D.sat p.1.1 U.1.1 ∨ E.sat p.1.2 U.1.2
        map_top' := eq_true (.inl (sat_top (D := D)))
        map_inf' := fun U V => propext <| by
          change (D.sat p.1.1 (U.1.1 ⊓ V.1.1) ∨ E.sat p.1.2 (U.1.2 ⊓ V.1.2)) ↔ _ ∧ _
          rcases p.2 with h | h
          · exact ((coal_sat_iff (U ⊓ V).2).1 h).trans (sat_inf.trans
              (and_congr ((coal_sat_iff U.2).1 h) ((coal_sat_iff V.2).1 h)).symm)
          · exact ((coal_sat_iff (U ⊓ V).2).2 h).trans (sat_inf.trans
              (and_congr ((coal_sat_iff U.2).2 h) ((coal_sat_iff V.2).2 h)).symm)
        map_sSup' := fun T => propext <| by
          change (D.sat p.1.1 (sSup (Prod.fst '' (Subtype.val '' T))) ∨
            E.sat p.1.2 (sSup (Prod.snd '' (Subtype.val '' T)))) ↔ sSup (_ '' T)
          rw [sSup_Prop_eq, sat_sSup, sat_sSup]
          constructor
          · rintro (⟨_, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, h⟩ | ⟨_, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, h⟩)
            exacts [⟨_, ⟨U, hU, rfl⟩, .inl h⟩, ⟨_, ⟨U, hU, rfl⟩, .inr h⟩]
          · rintro ⟨_, ⟨U, hU, rfl⟩, h | h⟩
            exacts [.inl ⟨_, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, h⟩, .inr ⟨_, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, h⟩] } }

theorem coal_sat {p : (coal hx₀ hy₀).pt} {U : (coal hx₀ hy₀).Ω} :
    (coal hx₀ hy₀).sat p U ↔ D.sat p.1.1 U.1.1 ∨ E.sat p.1.2 U.1.2 := Iff.rfl

/-- The coalesced sum has a bottom. -/
theorem isBottom_coal : (coal hx₀ hy₀).IsBottom ⟨(x₀, y₀), .inl hx₀⟩ := fun U => by
  refine (coal_sat hx₀ hy₀).trans ?_
  refine ((coal_sat_iff U.2).1 hx₀).trans ((hy₀ _).trans ⟨fun h => ?_, fun h => ?_⟩)
  · exact Subtype.ext (Prod.ext (U.2.2 h) h)
  · exact congrArg (fun U : (coal hx₀ hy₀).Ω => U.1.2) h

/-- The first component, as a frame homomorphism; it is the frame part of `D → D ⊕ E`. -/
def coalFst : FrameHom (coal hx₀ hy₀).Ω D.Ω :=
  letI := coalFrame hx₀ hy₀
  { toFun := fun U => U.1.1
    map_top' := rfl
    map_inf' := fun _ _ => rfl
    map_sSup' := fun T => congrArg sSup (Set.image_image _ _ T) }

/-- The second component. -/
def coalSnd : FrameHom (coal hx₀ hy₀).Ω E.Ω :=
  letI := coalFrame hx₀ hy₀
  { toFun := fun U => U.1.2
    map_top' := rfl
    map_inf' := fun _ _ => rfl
    map_sSup' := fun T => congrArg sSup (Set.image_image _ _ T) }

include hy₀ in
theorem bot_ne_top_of_isBottom : (⊥ : E.Ω) ≠ ⊤ := fun h => not_sat_bot ((hy₀ ⊥).2 h)

open Classical in
/-- The open `(a, false)`, which is `true` if `a` is. -/
noncomputable def coalInl (a : D.Ω) : (coal hx₀ hy₀).Ω :=
  if h : a = ⊤ then ⊤ else
    (⟨(a, ⊥), iff_of_false h (bot_ne_top_of_isBottom hy₀)⟩ : coalOpens D E)

open Classical in
/-- The open `(false, b)`, which is `true` if `b` is. -/
noncomputable def coalInr (b : E.Ω) : (coal hx₀ hy₀).Ω :=
  if h : b = ⊤ then ⊤ else
    (⟨(⊥, b), iff_of_false (bot_ne_top_of_isBottom hx₀) h⟩ : coalOpens D E)

theorem coalInl_top : coalInl hx₀ hy₀ ⊤ = ⊤ := dite_eq_left rfl

theorem coalInr_top : coalInr hx₀ hy₀ ⊤ = ⊤ := dite_eq_left rfl

theorem coalInl_of_ne {a : D.Ω} (h : a ≠ ⊤) : coalInl hx₀ hy₀ a =
    (⟨(a, ⊥), iff_of_false h (bot_ne_top_of_isBottom hy₀)⟩ : coalOpens D E) := dite_eq_right h

theorem coalInr_of_ne {b : E.Ω} (h : b ≠ ⊤) : coalInr hx₀ hy₀ b =
    (⟨(⊥, b), iff_of_false (bot_ne_top_of_isBottom hx₀) h⟩ : coalOpens D E) := dite_eq_right h

theorem coalInl_adjoint (a : D.Ω) (U : (coal hx₀ hy₀).Ω) :
    coalInl hx₀ hy₀ a ≤ U ↔ a ≤ coalFst hx₀ hy₀ U := by
  by_cases h : a = ⊤
  · rw [h, coalInl_top]
    exact ⟨fun h => h.1, fun h => ⟨h, (U.2.1 (top_le_iff.1 h)).ge⟩⟩
  · rw [coalInl_of_ne hx₀ hy₀ h]
    exact ⟨fun h => h.1, fun h => ⟨h, bot_le⟩⟩

theorem coalInr_adjoint (b : E.Ω) (U : (coal hx₀ hy₀).Ω) :
    coalInr hx₀ hy₀ b ≤ U ↔ b ≤ coalSnd hx₀ hy₀ U := by
  by_cases h : b = ⊤
  · rw [h, coalInr_top]
    exact ⟨fun h => h.2, fun h => ⟨(U.2.2 (top_le_iff.1 h)).ge, h⟩⟩
  · rw [coalInr_of_ne hx₀ hy₀ h]
    exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩

theorem coal_sat_inl {p : (coal hx₀ hy₀).pt} {a : D.Ω} :
    (coal hx₀ hy₀).sat p (coalInl hx₀ hy₀ a) ↔ D.sat p.1.1 a := by
  by_cases h : a = ⊤
  · rw [h, coalInl_top]
    exact iff_of_true sat_top sat_top
  · rw [coalInl_of_ne hx₀ hy₀ h]
    exact or_iff_left not_sat_bot

theorem coal_sat_inr {p : (coal hx₀ hy₀).pt} {b : E.Ω} :
    (coal hx₀ hy₀).sat p (coalInr hx₀ hy₀ b) ↔ E.sat p.1.2 b := by
  by_cases h : b = ⊤
  · rw [h, coalInr_top]
    exact iff_of_true sat_top sat_top
  · rw [coalInr_of_ne hx₀ hy₀ h]
    exact or_iff_right not_sat_bot

theorem IsSpatial.coal (hD : D.IsSpatial) (hE : E.IsSpatial) :
    (TopSystem.coal hx₀ hy₀).IsSpatial :=
  isSpatial_of_le fun U V h =>
    have h1 : U.1.1 ≤ V.1.1 := hD.le_of_forall_sat fun x hx =>
      ((coal_sat_iff V.2).2 hy₀).1 (h ⟨(x, y₀), .inr hy₀⟩ (.inl hx))
    have h2 : U.1.2 ≤ V.1.2 := hE.le_of_forall_sat fun y hy =>
      ((coal_sat_iff V.2).1 hx₀).1 (h ⟨(x₀, y), .inl hx₀⟩ (.inr hy))
    show U.1 ≤ V.1 from ⟨h1, h2⟩

/-- The specialization order of the coalesced sum is componentwise. -/
theorem spec_coal_iff {p q : (coal hx₀ hy₀).pt} :
    (coal hx₀ hy₀).Spec p q ↔ D.Spec p.1.1 q.1.1 ∧ E.Spec p.1.2 q.1.2 :=
  ⟨fun h => ⟨fun _ ha => (coal_sat_inl hx₀ hy₀).1 (h _ ((coal_sat_inl hx₀ hy₀).2 ha)),
    fun _ hb => (coal_sat_inr hx₀ hy₀).1 (h _ ((coal_sat_inr hx₀ hy₀).2 hb))⟩,
    fun ⟨h1, h2⟩ _ hU => hU.imp (h1 _) (h2 _)⟩

/-- Opens `(a, false)` and `(false, b)` other than `true` are disjoint. -/
theorem coalInl_inf_coalInr {a : D.Ω} {b : E.Ω} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    coalInl hx₀ hy₀ a ⊓ coalInr hx₀ hy₀ b = ⊥ := by
  rw [coalInl_of_ne hx₀ hy₀ ha, coalInr_of_ne hx₀ hy₀ hb]
  have h1 : a ⊓ ⊥ ≤ (⊥ : (coal hx₀ hy₀).Ω).1.1 := inf_le_right.trans bot_le
  have h2 : ⊥ ⊓ b ≤ (⊥ : (coal hx₀ hy₀).Ω).1.2 := inf_le_left.trans bot_le
  exact le_bot_iff.1 (show (a ⊓ ⊥, ⊥ ⊓ b) ≤ (⊥ : (coal hx₀ hy₀).Ω).1 from ⟨h1, h2⟩)

theorem coalInl_inf (a b : D.Ω) :
    coalInl hx₀ hy₀ (a ⊓ b) = coalInl hx₀ hy₀ a ⊓ coalInl hx₀ hy₀ b := by
  by_cases ha : a = ⊤
  · rw [ha, coalInl_top, top_inf_eq, top_inf_eq]
  by_cases hb : b = ⊤
  · rw [hb, coalInl_top, inf_top_eq, inf_top_eq]
  rw [coalInl_of_ne hx₀ hy₀ ha, coalInl_of_ne hx₀ hy₀ hb,
    coalInl_of_ne hx₀ hy₀ fun h => ha (inf_eq_top_iff.1 h).1]
  exact Subtype.ext (Prod.ext rfl (inf_idem _).symm)

theorem coalInr_inf (a b : E.Ω) :
    coalInr hx₀ hy₀ (a ⊓ b) = coalInr hx₀ hy₀ a ⊓ coalInr hx₀ hy₀ b := by
  by_cases ha : a = ⊤
  · rw [ha, coalInr_top, top_inf_eq, top_inf_eq]
  by_cases hb : b = ⊤
  · rw [hb, coalInr_top, inf_top_eq, inf_top_eq]
  rw [coalInr_of_ne hx₀ hy₀ ha, coalInr_of_ne hx₀ hy₀ hb,
    coalInr_of_ne hx₀ hy₀ fun h => ha (inf_eq_top_iff.1 h).1]
  exact Subtype.ext (Prod.ext (inf_idem _).symm rfl)

theorem IsLocalic.coal (hD : D.IsLocalic) (hE : E.IsLocalic) :
    (TopSystem.coal hx₀ hy₀).IsLocalic := by
  rw [isLocalic_iff_bijective] at hD hE ⊢
  constructor
  · intro p q h
    refine Subtype.ext (Prod.ext (hD.1 (DFunLike.ext _ _ fun a => propext ?_))
      (hE.1 (DFunLike.ext _ _ fun b => propext ?_)))
    · rw [← coal_sat_inl hx₀ hy₀, ← coal_sat_inl hx₀ hy₀, h]
    · rw [← coal_sat_inr hx₀ hy₀, ← coal_sat_inr hx₀ hy₀, h]
  · intro φ
    obtain ⟨x, hx⟩ := hD.2
      { toFun := fun a => φ (coalInl hx₀ hy₀ a)
        map_top' := by rw [coalInl_top, map_top]
        map_inf' := fun a b => by rw [coalInl_inf, map_inf]
        map_sSup' := fun S => by
          rw [sSup_of_adjoint (coalInl_adjoint hx₀ hy₀), map_sSup, Set.image_image] }
    obtain ⟨y, hy⟩ := hE.2
      { toFun := fun a => φ (coalInr hx₀ hy₀ a)
        map_top' := by rw [coalInr_top, map_top]
        map_inf' := fun a b => by rw [coalInr_inf, map_inf]
        map_sSup' := fun S => by
          rw [sSup_of_adjoint (coalInr_adjoint hx₀ hy₀), map_sSup, Set.image_image] }
    have hx (a : D.Ω) : D.sat x a ↔ φ (coalInl hx₀ hy₀ a) := iff_of_eq (DFunLike.congr_fun hx a)
    have hy (a : E.Ω) : E.sat y a ↔ φ (coalInr hx₀ hy₀ a) := iff_of_eq (DFunLike.congr_fun hy a)
    have hxy : D.IsBottom x ∨ E.IsBottom y := by
      by_contra! h
      obtain ⟨h1, h2⟩ := h
      have h1 : ∃ a, D.sat x a ∧ a ≠ ⊤ := by
        by_contra! h
        exact h1 fun a => ⟨h a, fun ha => ha ▸ sat_top⟩
      have h2 : ∃ a, E.sat y a ∧ a ≠ ⊤ := by
        by_contra! h
        exact h2 fun a => ⟨h a, fun ha => ha ▸ sat_top⟩
      obtain ⟨a, ha, ha'⟩ := h1
      obtain ⟨b, hb, hb'⟩ := h2
      have : φ (coalInl hx₀ hy₀ a ⊓ coalInr hx₀ hy₀ b) := by
        rw [map_inf]
        exact ⟨(hx a).1 ha, (hy b).1 hb⟩
      rw [coalInl_inf_coalInr hx₀ hy₀ ha' hb', map_bot] at this
      exact this
    refine ⟨⟨(x, y), hxy⟩, DFunLike.ext _ _ fun U => propext ?_⟩
    have hU : U = coalInl hx₀ hy₀ U.1.1 ⊔ coalInr hx₀ hy₀ U.1.2 := by
      apply le_antisymm
      · exact ⟨(coalInl_adjoint hx₀ hy₀ _ _).1 le_sup_left,
          (coalInr_adjoint hx₀ hy₀ _ _).1 le_sup_right⟩
      · exact sup_le ((coalInl_adjoint hx₀ hy₀ _ _).2 le_rfl)
          ((coalInr_adjoint hx₀ hy₀ _ _).2 le_rfl)
    conv_rhs => rw [hU, map_sup]
    exact (coal_sat hx₀ hy₀).trans (or_congr (hx _) (hy _))

/-- In the coalesced sum every open is a join of opens `(p, false)` and `(false, q)` with `p` and
`q` compact coprimes. -/
theorem coal_sSup_coprimes (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)
    (U : (coal hx₀ hy₀).Ω) : sSup {r : (coal hx₀ hy₀).Ω |
      ((∃ p, IsCompletelyCoprime p ∧ coalInl hx₀ hy₀ p = r) ∨
        ∃ q, IsCompletelyCoprime q ∧ coalInr hx₀ hy₀ q = r) ∧ r ≤ U} = U := by
  refine le_antisymm (sSup_le fun _ h => h.2) ⟨?_, ?_⟩
  · conv_lhs => rw [← hD.sSup_coprimes U.1.1]
    refine sSup_le fun p hp => (coalInl_adjoint hx₀ hy₀ p (sSup _)).1 ?_
    exact le_sSup ⟨.inl ⟨p, hp.1, rfl⟩, (coalInl_adjoint hx₀ hy₀ _ _).2 hp.2⟩
  · conv_lhs => rw [← hE.sSup_coprimes U.1.2]
    refine sSup_le fun p hp => (coalInr_adjoint hx₀ hy₀ p (sSup _)).1 ?_
    exact le_sSup ⟨.inr ⟨p, hp.1, rfl⟩, (coalInr_adjoint hx₀ hy₀ _ _).2 hp.2⟩

/-- Theorem 10.4.2: the compact coprimes of the coalesced sum. -/
theorem isCompletelyCoprime_coal_iff (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)
    {U : (coal hx₀ hy₀).Ω} : IsCompletelyCoprime U ↔
      (∃ p, IsCompletelyCoprime p ∧ coalInl hx₀ hy₀ p = U) ∨
        ∃ q, IsCompletelyCoprime q ∧ coalInr hx₀ hy₀ q = U := by
  constructor
  · intro h
    obtain ⟨_, ⟨h1, h2⟩, h3⟩ := h _ (coal_sSup_coprimes hx₀ hy₀ hD hE U).ge
    exact h2.antisymm h3 ▸ h1
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [hp.of_adjoint (coalInl_adjoint hx₀ hy₀), hp.of_adjoint (coalInr_adjoint hx₀ hy₀)]

/-- Theorem 10.4.2: the coalesced sum of spectral algebraic locales is spectral algebraic. -/
theorem IsSpectralAlgebraic.coal (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic) :
    (TopSystem.coal hx₀ hy₀).IsSpectralAlgebraic := by
  classical
  have := hD.coherent
  have := hE.coherent
  have hc {U : (TopSystem.coal hx₀ hy₀).Ω} := isCompletelyCoprime_coal_iff hx₀ hy₀ hD hE (U := U)
  have hbot : IsCompletelyCoprime (⊤ : (TopSystem.coal hx₀ hy₀).Ω) := fun S hS => by
    obtain ⟨s, hs, h⟩ := (sat_sSup S).1
      (sat_mono hS (sat_top (x := (⟨(x₀, y₀), .inl hx₀⟩ : (TopSystem.coal hx₀ hy₀).pt))))
    exact ⟨s, hs, ((isBottom_coal hx₀ hy₀ s).1 h).ge⟩
  refine isSpectralAlgebraic_of_coprimes (hD.localic.coal hx₀ hy₀ hE.localic) (fun U => ?_)
    ⟨{⊤}, by simpa using hbot, by simp⟩ ?_
  · refine le_antisymm (sSup_le fun _ h => h.2) ?_
    conv_lhs => rw [← coal_sSup_coprimes hx₀ hy₀ hD hE U]
    exact sSup_le_sSup fun r hr => ⟨hc.2 hr.1, hr.2⟩
  · intro r s hr hs
    have key (p : D.Ω) (q : E.Ω) (hp : IsCompletelyCoprime p) (hq : IsCompletelyCoprime q) :
        ∃ T : Finset (TopSystem.coal hx₀ hy₀).Ω, (∀ r ∈ T, IsCompletelyCoprime r) ∧
          T.sup id = coalInl hx₀ hy₀ p ⊓ coalInr hx₀ hy₀ q := by
      by_cases h1 : p = ⊤
      · exact ⟨{coalInr hx₀ hy₀ q}, by simpa using hc.2 (.inr ⟨q, hq, rfl⟩), by
          rw [h1, coalInl_top]; simp⟩
      by_cases h2 : q = ⊤
      · exact ⟨{coalInl hx₀ hy₀ p}, by simpa using hc.2 (.inl ⟨p, hp, rfl⟩), by
          rw [h2, coalInr_top]; simp⟩
      exact ⟨∅, by simp, by rw [coalInl_inf_coalInr hx₀ hy₀ h1 h2]; simp⟩
    rcases hc.1 hr with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
      rcases hc.1 hs with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨T, hT, h⟩ := exists_coprimes_of_adjoint (coalInl_adjoint hx₀ hy₀)
        (hD.exists_coprimes _ (IsCoherentFrame.inf_compact _ _ hp.compact hq.compact))
      exact ⟨T, fun r hr => hc.2 (.inl (hT r hr)), h.trans (coalInl_inf hx₀ hy₀ p q)⟩
    · exact key p q hp hq
    · rw [inf_comm]
      exact key q p hq hp
    · obtain ⟨T, hT, h⟩ := exists_coprimes_of_adjoint (coalInr_adjoint hx₀ hy₀)
        (hE.exists_coprimes _ (IsCoherentFrame.inf_compact _ _ hp.compact hq.compact))
      exact ⟨T, fun r hr => hc.2 (.inr (hT r hr)), h.trans (coalInr_inf hx₀ hy₀ p q)⟩

variable (D E) in
/-- The relations of Theorem 10.4.2. -/
inductive CoalRel [IsCoherentFrame D.Ω] [IsCoherentFrame E.Ω] :
    FreeFrame (Compacts D.Ω ⊕ Compacts E.Ω) → FreeFrame (Compacts D.Ω ⊕ Compacts E.Ω) → Prop
  | left {a b} (h : SublatticeRel (Sum.inl : Compacts D.Ω → _) a b) : CoalRel a b
  | right {a b} (h : SublatticeRel (Sum.inr : Compacts E.Ω → _) a b) : CoalRel a b
  | top_left : CoalRel ⊤ (.of (.inl ⊤))
  | top_right : CoalRel ⊤ (.of (.inr ⊤))
  | disjoint (a : Compacts D.Ω) (b : Compacts E.Ω) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
      CoalRel (.of (.inl a) ⊓ .of (.inr b)) ⊥

theorem exists_compact_of_not_isBottom [IsCoherentFrame D.Ω] {z : D.pt} (h : ¬ D.IsBottom z) :
    ∃ k : Compacts D.Ω, D.sat z k.1 ∧ k ≠ ⊤ := by
  by_contra! hc
  refine h fun a => ⟨fun ha => ?_, fun ha => ha ▸ sat_top⟩
  obtain ⟨k, hk, hka, hz⟩ := sat_iff_exists_compact.1 ha
  exact top_le_iff.1 (hka.trans' (congrArg Subtype.val (hc ⟨k, hk⟩ hz)).ge)

/-- Theorem 10.4.2: the presentation of the coalesced sum. -/
theorem isPresentedBy_coal (hD : D.IsSpectral) (hE : E.IsSpectral) :
    haveI := hD.coherent
    haveI := hE.coherent
    IsPresentedBy (CoalRel D E)
      (Sum.elim (fun a => coalInl hx₀ hy₀ a.1) fun b => coalInr hx₀ hy₀ b.1) := by
  have := hD.coherent
  have := hE.coherent
  have hs : (coal hx₀ hy₀).IsSpatial := hD.isSpatial.coal hx₀ hy₀ hE.isSpatial
  refine isPresentedBy_of_points ?_ (hs.validates ?_) ?_ fun U => hs.exists_eq_sSup ?_
  · rintro _ _ (h | h | _ | _ | _)
    exacts [isCoherentRel_sublatticeRel _ _ h, isCoherentRel_sublatticeRel _ _ h,
      ⟨.top, .of _⟩, ⟨.top, .of _⟩, ⟨.inf (.of _) (.of _), .bot⟩]
  · rintro p _ _ (h | h | _ | _ | ⟨a, b, ha, hb⟩)
    · exact sat_validates (ι := Sum.inl) (x := p.1.1) (fun _ => coal_sat_inl hx₀ hy₀) _ _ h
    · exact sat_validates (ι := Sum.inr) (x := p.1.2) (fun _ => coal_sat_inr hx₀ hy₀) _ _ h
    · rw [FreeFrame.lift_of]
      exact fun _ => (coal_sat_inl hx₀ hy₀).2 (sat_top (D := D))
    · rw [FreeFrame.lift_of]
      exact fun _ => (coal_sat_inr hx₀ hy₀).2 (sat_top (D := E))
    · rw [map_inf, FreeFrame.lift_of, FreeFrame.lift_of]
      rintro ⟨h1, h2⟩
      rcases p.2 with h | h
      · exact (ha (Subtype.ext ((h _).1 ((coal_sat_inl hx₀ hy₀).1 h1)))).elim
      · exact (hb (Subtype.ext ((h _).1 ((coal_sat_inr hx₀ hy₀).1 h2)))).elim
  · intro φ hφ
    have h1 := hφ _ _ .top_left
    have h2 := hφ _ _ .top_right
    rw [FreeFrame.lift_of, map_top] at h1 h2
    obtain ⟨x, hx⟩ := hD.localic.exists_pt_of_validates (ι := Sum.inl)
      (fun a b h => hφ a b (.left h)) (h1 trivial)
    obtain ⟨y, hy⟩ := hE.localic.exists_pt_of_validates (ι := Sum.inr)
      (fun a b h => hφ a b (.right h)) (h2 trivial)
    have hxy : D.IsBottom x ∨ E.IsBottom y := by
      by_contra! h
      obtain ⟨a, ha, ha'⟩ := exists_compact_of_not_isBottom h.1
      obtain ⟨b, hb, hb'⟩ := exists_compact_of_not_isBottom h.2
      have := hφ _ _ (.disjoint a b ha' hb')
      rw [map_inf, map_bot, FreeFrame.lift_of, FreeFrame.lift_of] at this
      exact this ⟨(hx a).1 ha, (hy b).1 hb⟩
    refine ⟨⟨(x, y), hxy⟩, ?_⟩
    rintro (a | b)
    exacts [(coal_sat_inl hx₀ hy₀).trans (hx a), (coal_sat_inr hx₀ hy₀).trans (hy b)]
  · rintro p (h | h)
    · obtain ⟨k, hk, hka, hxk⟩ := sat_iff_exists_compact.1 h
      exact exists_inf_of_mem (.inl ⟨k, hk⟩) ((coalInl_adjoint hx₀ hy₀ _ _).2 hka)
        ((coal_sat_inl hx₀ hy₀).2 hxk)
    · obtain ⟨k, hk, hka, hxk⟩ := sat_iff_exists_compact.1 h
      exact exists_inf_of_mem (.inr ⟨k, hk⟩) ((coalInr_adjoint hx₀ hy₀ _ _).2 hka)
        ((coal_sat_inr hx₀ hy₀).2 hxk)

end Coalesced

end TopologyViaLogic.TopSystem
