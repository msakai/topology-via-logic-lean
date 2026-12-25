module

public import TopologyViaLogic.Chapter10.Basic

/-!
# Section 10.2: bottoms and lifting
-/

@[expose] public section

open Order

universe u v u₁ v₁ u₂ v₂

namespace TopologyViaLogic

/-- Proposition 10.2.2: a Scott continuous function on a cpo has a least fixpoint. -/
theorem exists_least_fixpoint {D : Type u} [PartialOrder D] [OrderBot D] (hD : IsDcpo D)
    {f : D → D} (hf : UpperScottContinuous f) : ∃ x, f x = x ∧ ∀ y, f y ≤ y → x ≤ y := by
  have hmono : Monotone fun n => f^[n] ⊥ := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hf.monotone ih
  let c : OmegaChain D := ⟨_, hmono⟩
  obtain ⟨x, hx⟩ := hD (Set.range c.1) ⟨_, 0, rfl⟩ c.directedOn_range
  have hfx := hf (Set.range_nonempty c.1) c.directedOn_range hx
  refine ⟨x, hfx.unique ⟨?_, fun y hy => hx.2 ?_⟩, fun y hy => hx.2 ?_⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hx.1 ⟨n + 1, Function.iterate_succ_apply' f n ⊥⟩
  · rintro _ ⟨n, rfl⟩
    refine (hmono n.le_succ).trans (hy ⟨_, ⟨n, rfl⟩, ?_⟩)
    exact (Function.iterate_succ_apply' f n ⊥).symm
  · rintro _ ⟨n, rfl⟩
    change f^[n] ⊥ ≤ y
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hf.monotone ih).trans hy

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

/-- Definition 10.2.1: `x` is a bottom of `D` if it satisfies no open but `true`. -/
def IsBottom (D : TopSystem.{u, v}) (x : D.pt) : Prop := ∀ a, D.sat x a ↔ a = ⊤

/-- A bottom is a least point in the specialization order. -/
theorem IsBottom.spec {x : D.pt} (h : D.IsBottom x) (y : D.pt) : D.Spec x y := fun a ha => by
  rw [(h a).1 ha]
  exact sat_top

theorem IsBottom.unique (hD : D.IsLocalic) {x y : D.pt} (hx : D.IsBottom x)
    (hy : D.IsBottom y) : x = y :=
  (isLocalic_iff_bijective.1 hD).1 (DFunLike.ext _ _ fun a => propext ((hx a).trans (hy a).symm))

/-- In a spatial system, being a bottom is the same as being a least point. -/
theorem IsSpatial.isBottom_iff (hD : D.IsSpatial) {x : D.pt} :
    D.IsBottom x ↔ ∀ y, D.Spec x y := by
  refine ⟨fun h => h.spec, fun h a => ⟨fun ha => ?_, fun ha => ha ▸ sat_top⟩⟩
  exact top_le_iff.1 (hD.le_of_forall_sat fun y _ => h y a ha)

/-- Definition 10.2.1: strictness of a continuous map. -/
def Hom.IsStrict (f : Hom D E) : Prop := ∀ x, D.IsBottom x → E.IsBottom (f.pt x)

/-- Proposition 10.2.3: the points of a spectral algebraic locale have a bottom iff `true` is
coprime. -/
theorem IsSpectral.exists_isBottom_iff (hD : D.IsSpectral) :
    (∃ x, D.IsBottom x) ↔ IsCompletelyCoprime (⊤ : D.Ω) := by
  constructor
  · rintro ⟨x, hx⟩ S hS
    obtain ⟨s, hs, hxs⟩ := (sat_sSup S).1 (sat_mono hS (sat_top (x := x)))
    exact ⟨s, hs, ((hx s).1 hxs).ge⟩
  · intro h
    exact ⟨hD.localic.coprimePoint h, fun a => (hD.localic.sat_coprimePoint h).trans top_le_iff⟩

theorem IsSpectral.isCompletelyCoprime_top_iff (hD : D.IsSpectral) :
    IsCompletelyCoprime (⊤ : D.Ω) ↔ IsCoprimeElem (⊤ : D.Ω) :=
  isCompletelyCoprime_iff.trans (and_iff_right hD.coherent.top_compact)

section Lift

/-- The opens of the lifting: either the new `true`, or an open of `D`. They are represented as
pairs `(p, a)`, where `p` says whether the bottom satisfies the open. -/
def liftOpens (D : TopSystem.{u, v}) : Set (Prop × D.Ω) := {p | p.1 → p.2 = ⊤}

theorem liftOpens_top : ⊤ ∈ liftOpens D := fun _ => rfl

theorem liftOpens_inf : ∀ a ∈ liftOpens D, ∀ b ∈ liftOpens D, a ⊓ b ∈ liftOpens D :=
  fun a ha b hb h => by
    change a.2 ⊓ b.2 = ⊤
    rw [ha h.1, hb h.2, inf_top_eq]

theorem liftOpens_sSup : ∀ T ⊆ liftOpens D, sSup T ∈ liftOpens D := fun T hT h => by
  change sSup (Prod.snd '' T) = ⊤
  have h : sSup (Prod.fst '' T) := h
  rw [sSup_Prop_eq] at h
  obtain ⟨_, ⟨p, hp, rfl⟩, hp1⟩ := h
  exact top_le_iff.1 ((hT hp hp1).ge.trans (le_sSup ⟨p, hp, rfl⟩))

/-- The frame of opens of the lifting. -/
abbrev LiftFrame (D : TopSystem.{u, v}) : Type v := liftOpens D

instance : Frame (LiftFrame D) :=
  subFrame (liftOpens D) liftOpens_top liftOpens_inf liftOpens_sSup

/-- The inclusion of the opens of the lifting in the product. -/
def liftIncl (D : TopSystem.{u, v}) : FrameHom (LiftFrame D) (Prop × D.Ω) :=
  subFrameIncl (liftOpens D) liftOpens_top liftOpens_inf liftOpens_sSup

/-- Definition 10.2.4: the lifting `D⊥`. The points are those of `D` (`up x`, here `some x`),
together with a new bottom (`none`). -/
def lift (D : TopSystem.{u, v}) : TopSystem.{u, v} where
  pt := Option D.pt
  Ω := LiftFrame D
  sat
    | none => (fstFrameHom Prop D.Ω).comp (liftIncl D)
    | some x => ((D.sat x).comp (sndFrameHom Prop D.Ω)).comp (liftIncl D)

/-- The open `lift a`. -/
def liftOpen (a : D.Ω) : (lift D).Ω := (⟨(False, a), False.elim⟩ : LiftFrame D)

@[simp] theorem sat_some_liftOpen {x : D.pt} {a : D.Ω} :
    (lift D).sat (some x) (liftOpen a) ↔ D.sat x a := Iff.rfl

@[simp] theorem not_sat_none_liftOpen {a : D.Ω} : ¬ (lift D).sat none (liftOpen a) := id

/-- The opens of the lifting are the `lift a` and a new `true`. -/
theorem eq_top_or_liftOpen (U : (lift D).Ω) : U = ⊤ ∨ ∃ a, liftOpen a = U := by
  obtain ⟨⟨p, a⟩, h⟩ := (U : LiftFrame D)
  by_cases hp : p
  · have ha : a = ⊤ := h hp
    subst ha
    exact .inl (Subtype.ext (Prod.ext (eq_true hp) rfl))
  · exact .inr ⟨a, Subtype.ext (Prod.ext (eq_false hp).symm rfl)⟩

theorem liftOpen_le_liftOpen {a b : D.Ω} : liftOpen a ≤ liftOpen b ↔ a ≤ b :=
  ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩

theorem not_top_le_liftOpen {a : D.Ω} : ¬ (⊤ : (lift D).Ω) ≤ liftOpen a := fun h => h.1 trivial

theorem liftOpen_inf (a b : D.Ω) : liftOpen (a ⊓ b) = liftOpen a ⊓ liftOpen b :=
  Subtype.ext (Prod.ext (propext ⟨False.elim, fun h => h.1⟩) rfl)

/-- The inclusion of `D` in its lifting. -/
def up (D : TopSystem.{u, v}) : Hom D (lift D) where
  pt := some
  Ω := (sndFrameHom Prop D.Ω).comp (liftIncl D)
  sat_iff _ _ := Iff.rfl

theorem liftOpen_adjoint (a : D.Ω) (U : (lift D).Ω) : liftOpen a ≤ U ↔ a ≤ (up D).Ω U :=
  ⟨fun h => h.2, fun h => ⟨False.elim, h⟩⟩

theorem liftOpen_sSup (S : Set D.Ω) : liftOpen (sSup S) = sSup (liftOpen '' S) :=
  sSup_of_adjoint liftOpen_adjoint S

theorem liftOpen_bot : liftOpen (⊥ : D.Ω) = ⊥ := by simpa using liftOpen_sSup (D := D) ∅

/-- The new point is a bottom. -/
theorem isBottom_lift : (lift D).IsBottom none := fun U => by
  rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
  · exact iff_of_true sat_top rfl
  · exact iff_of_false not_sat_none_liftOpen fun h => not_top_le_liftOpen h.ge

theorem spec_lift_some_iff {x y : D.pt} : (lift D).Spec (some x) (some y) ↔ D.Spec x y := by
  refine ⟨fun h a ha => h (liftOpen a) ha, fun h U hU => ?_⟩
  rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
  · exact sat_top
  · exact h a hU

theorem not_spec_lift_none {x : D.pt} : ¬ (lift D).Spec (some x) none :=
  fun h => h (liftOpen ⊤) (sat_top (D := D))

theorem up_Ω_liftOpen (a : D.Ω) : (up D).Ω (liftOpen a) = a := rfl

/-- Proposition 10.2.5: lifting preserves localicity. -/
theorem IsLocalic.lift (hD : D.IsLocalic) : (TopSystem.lift D).IsLocalic := by
  rw [isLocalic_iff_bijective] at hD ⊢
  constructor
  · rintro (_ | x) (_ | y) h
    · rfl
    · exact ((iff_of_eq (DFunLike.congr_fun h (liftOpen ⊤))).2 (sat_top (D := D))).elim
    · exact ((iff_of_eq (DFunLike.congr_fun h (liftOpen ⊤))).1 (sat_top (D := D))).elim
    · exact congrArg some (hD.1 (DFunLike.ext _ _ fun a => DFunLike.congr_fun h (liftOpen a)))
  · intro φ
    by_cases h : φ (liftOpen ⊤)
    · let ψ : FrameHom D.Ω Prop :=
        { toFun := fun a => φ (liftOpen a)
          map_top' := eq_true h
          map_inf' := fun a b => by rw [liftOpen_inf, map_inf]
          map_sSup' := fun S => by rw [liftOpen_sSup, map_sSup, Set.image_image, Set.image] }
      obtain ⟨x, hx⟩ := hD.2 ψ
      refine ⟨some x, DFunLike.ext _ _ fun U => ?_⟩
      rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
      · rw [map_top, map_top]
      · exact DFunLike.congr_fun hx a
    · refine ⟨none, DFunLike.ext _ _ fun U => ?_⟩
      rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
      · rw [map_top, map_top]
      · exact propext (iff_of_false not_sat_none_liftOpen fun ha =>
          h (OrderHomClass.mono φ (liftOpen_le_liftOpen.2 le_top) ha))

theorem IsSpatial.lift (hD : D.IsSpatial) : (TopSystem.lift D).IsSpatial := by
  refine ((isSpatial_tfae _).out 1 3).2 fun U V h => ?_
  rcases eq_top_or_liftOpen V with rfl | ⟨b, rfl⟩
  · exact le_top
  rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
  · exact (h none sat_top).elim
  · exact liftOpen_le_liftOpen.2 (hD.le_of_forall_sat fun x hx => h (some x) hx)

/-- The new `true` is completely coprime. -/
theorem isCompletelyCoprime_lift_top : IsCompletelyCoprime (⊤ : (lift D).Ω) := fun S hS => by
  obtain ⟨s, hs, h⟩ := (sat_sSup S).1 (sat_mono hS (sat_top (x := (none : (lift D).pt))))
  exact ⟨s, hs, ((isBottom_lift s).1 h).ge⟩

/-- `lift a` is completely coprime iff `a` is. -/
theorem isCompletelyCoprime_liftOpen_iff {a : D.Ω} :
    IsCompletelyCoprime (liftOpen a) ↔ IsCompletelyCoprime a := by
  constructor
  · intro h S hS
    obtain ⟨_, ⟨s, hs, rfl⟩, hle⟩ := h (liftOpen '' S)
      (liftOpen_sSup S ▸ liftOpen_le_liftOpen.2 hS)
    exact ⟨s, hs, liftOpen_le_liftOpen.1 hle⟩
  · exact fun h => h.of_adjoint liftOpen_adjoint

/-- `lift a` is compact iff `a` is. -/
theorem isCompactElement_liftOpen_iff {a : D.Ω} :
    IsCompactElement (liftOpen a) ↔ IsCompactElement a := by
  rw [isCompactElement_iff_le_of_directed_sSup_le, isCompactElement_iff_le_of_directed_sSup_le]
  constructor
  · intro h S hne hd hS
    obtain ⟨_, ⟨s, hs, rfl⟩, hle⟩ := h (liftOpen '' S) (hne.image _)
      (hd.image_of_monotone fun _ _ => liftOpen_le_liftOpen.2)
      (liftOpen_sSup S ▸ liftOpen_le_liftOpen.2 hS)
    exact ⟨s, hs, liftOpen_le_liftOpen.1 hle⟩
  · intro h S hne hd hS
    obtain ⟨_, ⟨s, hs, rfl⟩, hle⟩ := h ((up D).Ω '' S) (hne.image _)
      (hd.image_of_monotone (OrderHomClass.mono (up D).Ω)) (by
        rw [← map_sSup]
        exact hS.2)
    exact ⟨s, hs, False.elim, hle⟩

/-- Proposition 10.2.5: lifting preserves spectrality. -/
theorem IsSpectral.lift (hD : D.IsSpectral) : (TopSystem.lift D).IsSpectral := by
  have := hD.coherent
  refine ⟨hD.localic.lift, ⟨fun U => le_antisymm (sSup_le fun _ h => h.2) ?_,
    isCompletelyCoprime_lift_top.compact, fun U V hU hV => ?_⟩⟩
  · rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
    · exact le_sSup ⟨isCompletelyCoprime_lift_top.compact, le_rfl⟩
    · conv_lhs => rw [← IsCoherentFrame.sSup_compactsBelow a, liftOpen_sSup]
      refine sSup_le_sSup ?_
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨isCompactElement_liftOpen_iff.2 hk.1, liftOpen_le_liftOpen.2 hk.2⟩
  · rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
    · rwa [top_inf_eq]
    rcases eq_top_or_liftOpen V with rfl | ⟨b, rfl⟩
    · rwa [inf_top_eq]
    rw [isCompactElement_liftOpen_iff] at hU hV
    rw [← liftOpen_inf, isCompactElement_liftOpen_iff]
    exact IsCoherentFrame.inf_compact a b hU hV

/-- Proposition 10.2.5: lifting preserves spectral algebraicity. -/
theorem IsSpectralAlgebraic.lift (hD : D.IsSpectralAlgebraic) :
    (TopSystem.lift D).IsSpectralAlgebraic := by
  classical
  refine ⟨hD.toIsSpectral.lift, fun U hU => ?_⟩
  rcases eq_top_or_liftOpen U with rfl | ⟨a, rfl⟩
  · exact ⟨{⊤}, by simpa using isCompletelyCoprime_lift_top, by simp⟩
  · obtain ⟨S, hS, rfl⟩ := hD.exists_coprimes a (isCompactElement_liftOpen_iff.1 hU)
    refine ⟨S.image liftOpen, fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact isCompletelyCoprime_liftOpen_iff.2 (hS q hq)
    · rw [Finset.sup_id_eq_sSup, Finset.sup_id_eq_sSup, liftOpen_sSup, Finset.coe_image]

/-- The compact coprime opens of the lifting. -/
theorem isCompletelyCoprime_lift_iff {U : (lift D).Ω} :
    IsCompletelyCoprime U ↔ U = ⊤ ∨ ∃ p, IsCompletelyCoprime p ∧ liftOpen p = U := by
  constructor
  · intro h
    exact (eq_top_or_liftOpen U).imp_right fun ⟨a, ha⟩ =>
      ⟨a, isCompletelyCoprime_liftOpen_iff.1 (ha ▸ h), ha⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    exacts [isCompletelyCoprime_lift_top, isCompletelyCoprime_liftOpen_iff.2 hp]

end Lift

section Functor

variable {F : TopSystem.{u₂, v₂}}

/-- Lifting acts on continuous maps, by a strict map. (This is used in Section 10.7.) -/
def liftMap (f : Hom D E) : Hom (lift D) (lift E) where
  pt := Option.map f.pt
  Ω :=
    { toFun := fun U => (⟨(U.1.1, f.Ω U.1.2), fun h => by
        change f.Ω U.1.2 = ⊤
        rw [U.2 h, map_top]⟩ : LiftFrame D)
      map_top' := Subtype.ext (Prod.ext rfl (map_top f.Ω))
      map_inf' := fun _ _ => Subtype.ext (Prod.ext rfl (map_inf f.Ω _ _))
      map_sSup' := fun S => Subtype.ext (Prod.ext (by
          change sSup (Prod.fst '' (Subtype.val '' S)) =
            sSup (Prod.fst '' (Subtype.val '' (_ '' S)))
          rw [Set.image_image, Set.image_image]
          exact congrArg sSup (Set.image_image _ _ _)) (by
          change f.Ω (sSup (Prod.snd '' (Subtype.val '' S))) =
            sSup (Prod.snd '' (Subtype.val '' (_ '' S)))
          rw [map_sSup, Set.image_image, Set.image_image, Set.image_image]
          exact congrArg sSup (Set.image_image _ _ _))) }
  sat_iff
    | none, _ => Iff.rfl
    | some x, U => f.sat_iff x U.1.2

theorem liftMap_id : liftMap (Hom.id D) = Hom.id (lift D) :=
  Hom.ext (funext fun x => by cases x <;> rfl) rfl

theorem liftMap_comp (f : Hom D E) (g : Hom E F) :
    liftMap (f ⨾ g) = liftMap f ⨾ liftMap g :=
  Hom.ext (funext fun x => by cases x <;> rfl) rfl

theorem isStrict_liftMap (f : Hom D E) : (liftMap f).pt none = none := rfl

end Functor

end TopSystem

end TopologyViaLogic
