module

public import TopologyViaLogic.Chapter10.FunctionSpaces
public import TopologyViaLogic.Chapter8.BitStreams

/-!
# Section 10.7: domain equations

The Kahn domain `D = X*ω` over a discrete space `X` solves the domain equation `D ≅ (X × D)⊥`; for
`X = 2` this is the domain of bit streams. We also identify its points with the coherent sequences
of finite truncations, and compute the recursively defined function of Example 10.5.2.

The solution of `D ≅ [D → D]⊥` by the bilimit construction, which the book sketches in the text and
develops in Exercises 7 to 16, is in `TopologyViaLogic.Chapter10.RecursiveDomains`.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁

namespace TopologyViaLogic

variable {X : Type u} {Y : Type v}

namespace KSeq

/-- `unfold`: a sequence is either empty, or a symbol followed by a sequence. -/
def uncons : KSeq X → Option (X × KSeq X)
  | fin [] => none
  | fin (b :: l) => some (b, fin l)
  | inf f => some (f 0, inf fun n => f (n + 1))

@[simp] theorem uncons_nil : uncons (nil : KSeq X) = none := rfl

@[simp] theorem uncons_cons (b : X) (s : KSeq X) : uncons (cons b s) = some (b, s) := by
  cases s <;> rfl

/-- `fold`, the inverse of `unfold`. -/
def ofOption : Option (X × KSeq X) → KSeq X
  | none => nil
  | some p => cons p.1 p.2

theorem ofOption_uncons (s : KSeq X) : ofOption (uncons s) = s := by
  rcases s.eq_nil_or_cons with rfl | ⟨b, t, rfl⟩
  · rfl
  · rw [uncons_cons]
    rfl

theorem uncons_ofOption (p : Option (X × KSeq X)) : uncons (ofOption p) = p := by
  rcases p with _ | ⟨b, s⟩
  · rfl
  · exact uncons_cons b s

/-! ### Truncations -/

/-- The limit construction of the domain: a sequence is given by its truncations `s|n`, and every
sequence of lists `tₙ` of length at most `n` with `tₙ₊₁|n = tₙ` arises in this way. -/
noncomputable def takeEquiv : KSeq X ≃
    {t : ℕ → List X // (∀ n, (t n).length ≤ n) ∧ ∀ n, (t (n + 1)).take n = t n} :=
  .ofBijective (fun s =>
    ⟨fun n => s.take n, s.length_take_le, fun n => s.take_take n.le_succ⟩) <| by
    constructor
    · exact fun s t h => ext_take fun n => congrFun (congrArg Subtype.val h) n
    · rintro ⟨t, hlen, ht⟩
      have hle {m n : ℕ} (h : m ≤ n) : (t n).take m = t m := by
        induction n, h using Nat.le_induction with
        | base => exact List.take_of_length_le (hlen m)
        | succ n h ih => rw [← ih, ← ht n, List.take_take, min_eq_left h]
      suffices ∃ s : KSeq X, ∀ n, s.take n = t n from
        let ⟨s, hs⟩ := this; ⟨s, Subtype.ext (funext hs)⟩
      by_cases h : ∃ n, (t n).length < n
      · obtain ⟨n, hn⟩ := h
        refine ⟨fin (t n), fun m => ?_⟩
        change (t n).take m = t m
        rcases le_total m n with hmn | hnm
        · exact hle hmn
        · have h1 : (t m).take n = t n := hle hnm
          have h2 : (t m).length ≤ n := by
            by_contra! h
            have := congrArg List.length h1
            rw [List.length_take, min_eq_left h.le] at this
            omega
          rw [List.take_of_length_le h2] at h1
          rw [h1]
          exact List.take_of_length_le (hlen n |>.trans hnm)
      · push Not at h
        have hl (n) : (t n).length = n := (hlen n).antisymm (h n)
        refine ⟨inf fun n => (t (n + 1))[n]'(by rw [hl]; exact n.lt_succ_self), fun n => ?_⟩
        refine List.ext_getElem (by simp [take, hl]) fun i h1 h2 => ?_
        have hi : i < n := by rwa [hl] at h2
        have e := hle (show i + 1 ≤ n from hi)
        simp only [take, List.getElem_map, List.getElem_range]
        simp only [← e, List.getElem_take]

end KSeq

namespace TopSystem

section Equation

variable [TopologicalSpace X] [DiscreteTopology X]

variable (X) in
/-- The right hand side `(X × D)⊥` of the domain equation. -/
def streamFunctor (D : TopSystem.{u, u}) : TopSystem.{u, u} := lift (prod (ofSpace X) D)

/-- A discrete space is locally compact as a system. -/
theorem isLocallyCompact_discrete : (ofSpace X).IsLocallyCompact := fun x _ hx =>
  ⟨({x} : Set X), (⟨{x}, isOpen_discrete _⟩ : Opens X),
    isCompactSet_of_finite (Set.finite_singleton x), rfl, subset_rfl, Set.singleton_subset_iff.2 hx⟩

theorem isSpatial_streamFunctor {D : TopSystem.{u, u}} (hD : D.IsSpatial) :
    (streamFunctor X D).IsSpatial :=
  ((isSpatial_ofSpace X).prod hD isLocallyCompact_discrete).lift

omit [DiscreteTopology X] in
theorem spec_uncons {s t : KSeq X} (h : s ≤ t) :
    (streamFunctor X (kahn X)).Spec s.uncons t.uncons := by
  rcases s.eq_nil_or_cons with rfl | ⟨b, s, rfl⟩
  · exact isBottom_lift.spec _
  · obtain ⟨t', rfl, h'⟩ := KSeq.cons_le_iff.1 h
    rw [KSeq.uncons_cons, KSeq.uncons_cons]
    exact spec_lift_some_iff.2 (spec_prod_iff.2
      ⟨TopSystem.Spec.refl (D := ofSpace X) b, spec_kahn_iff.2 h'⟩)

omit [DiscreteTopology X] in
theorem exists_unfold_open (U : (streamFunctor X (kahn X)).Ω) :
    ∃ a : KahnFrame X, ∀ s, (kahn X).sat s a ↔ (streamFunctor X (kahn X)).sat s.uncons U := by
  let a : KahnFrame X := ⟨{l | (streamFunctor X (kahn X)).sat
    (KSeq.fin (OrderDual.ofDual l).list).uncons U}, fun l m h hl =>
      spec_uncons (KSeq.fin_le_iff.2 (KSeq.hasPrefix_fin.2 h)) _ hl⟩
  refine ⟨a, fun s => ⟨fun ⟨l, hl, hs⟩ => spec_uncons (KSeq.fin_le_iff.2 hs) _ hl, fun h => ?_⟩⟩
  rcases eq_top_or_liftOpen (D := prod (ofSpace X) (kahn X)) U with rfl | ⟨W, rfl⟩
  · have h' : (streamFunctor X (kahn X)).sat (KSeq.uncons KSeq.nil) ⊤ := sat_top
    exact ⟨⟨[]⟩, h', s.hasPrefix_nil⟩
  · rcases s.eq_nil_or_cons with rfl | ⟨b, s, rfl⟩
    · exact (not_sat_none_liftOpen h).elim
    · rw [KSeq.uncons_cons] at h
      obtain ⟨c, d, hcd, hb, l, hl, hs⟩ := prod_sat_iff.1 (sat_some_liftOpen.1 h)
      refine ⟨⟨b :: l.list⟩, ?_, KSeq.hasPrefix_cons.2 ⟨rfl, hs⟩⟩
      exact sat_some_liftOpen.2 (prod_sat_iff.2 ⟨c, d, hcd, hb, kahn_sat_fin.2 hl⟩)

theorem exists_fold_open (a : KahnFrame X) : ∃ U : (streamFunctor X (kahn X)).Ω,
    ∀ p, (streamFunctor X (kahn X)).sat p U ↔ (kahn X).sat (KSeq.ofOption p) a := by
  by_cases h : a.Mem ⟨[]⟩
  · refine ⟨⊤, fun p => iff_of_true sat_top ⟨⟨[]⟩, h, KSeq.hasPrefix_nil _⟩⟩
  let W : (prod (ofSpace X) (kahn X)).Ω := sSup {r | ∃ (b : X) (l : Word X), a.Mem ⟨b :: l.list⟩ ∧
    (tmul (⟨{b}, isOpen_discrete _⟩ : Opens X) (KahnFrame.starts l) : Tensor (Opens X) _) = r}
  refine ⟨liftOpen W, ?_⟩
  rintro (_ | ⟨b, s⟩)
  · refine iff_of_false not_sat_none_liftOpen ?_
    rintro ⟨⟨l⟩, hl, hs⟩
    cases l with
    | nil => exact h hl
    | cons c l => exact KSeq.not_hasPrefix_nil hs
  · refine sat_some_liftOpen.trans ((sat_sSup _).trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨c, l, hl, rfl⟩, hs⟩
      obtain ⟨hb, hs'⟩ := (prod_sat_tmul (D := ofSpace X) (E := kahn X) b s _ _).1 hs
      obtain rfl : b = c := hb
      exact ⟨_, hl, KSeq.hasPrefix_cons.2 ⟨rfl, kahn_sat_starts.1 hs'⟩⟩
    · rintro ⟨⟨l⟩, hl, hs⟩
      cases l with
      | nil => exact (h hl).elim
      | cons c l =>
        obtain ⟨rfl, hs'⟩ := KSeq.hasPrefix_cons.1 hs
        exact ⟨_, ⟨b, ⟨l⟩, hl, rfl⟩, (prod_sat_tmul (D := ofSpace X) (E := kahn X) b s _ _).2
          ⟨rfl, kahn_sat_starts.2 hs'⟩⟩

/-- The continuous map `unfold : D → (X × D)⊥`. -/
noncomputable def unfold : Hom (kahn X) (streamFunctor X (kahn X)) :=
  homOfSpatial isSpatial_kahn KSeq.uncons (fun U => (exists_unfold_open U).choose)
    fun s U => (exists_unfold_open U).choose_spec s

/-- The continuous map `fold : (X × D)⊥ → D`. -/
noncomputable def fold : Hom (streamFunctor X (kahn X)) (kahn X) :=
  homOfSpatial (isSpatial_streamFunctor isSpatial_kahn) KSeq.ofOption
    (fun a => (exists_fold_open a).choose) fun p a => (exists_fold_open a).choose_spec p

variable (X) in
/-- Section 10.7: the Kahn domain solves the domain equation `D ≅ (X × D)⊥`. -/
noncomputable def kahnEquation : Homeo (kahn X) (streamFunctor X (kahn X)) where
  hom := unfold
  inv := fold
  hom_inv := isSpatial_kahn.hom_ext KSeq.ofOption_uncons
  inv_hom := (isSpatial_streamFunctor isSpatial_kahn).hom_ext KSeq.uncons_ofOption

omit [DiscreteTopology X] in
@[simp] theorem unfold_nil : (unfold (X := X)).pt KSeq.nil = none := rfl

omit [DiscreteTopology X] in
@[simp] theorem unfold_cons (b : X) (s : KSeq X) : unfold.pt (KSeq.cons b s) = some (b, s) :=
  KSeq.uncons_cons b s

@[simp] theorem fold_none : (fold (X := X)).pt none = KSeq.nil := rfl

@[simp] theorem fold_some (b : X) (s : KSeq X) : fold.pt (some (b, s)) = KSeq.cons b s := rfl

end Equation

/-- Section 10.7: the domain of bit streams satisfies `D ≅ (2 × D)⊥`. -/
noncomputable def bitStreamEquation :
    Homeo (kahn Bool) (lift (prod (ofSpace Bool) (kahn Bool))) := kahnEquation Bool

end TopSystem

section Recursion

namespace KSeq

theorem isDcpo : IsDcpo (KSeq X) := fun S hne hd => by
  obtain ⟨x, hx⟩ := (isLocalic_kahn (X := X)).isDcpo_pt S hne fun s hs t ht =>
    let ⟨r, hr, h1, h2⟩ := hd s hs t ht
    ⟨r, hr, TopSystem.spec_kahn_iff.2 h1, TopSystem.spec_kahn_iff.2 h2⟩
  exact ⟨x, fun s hs => TopSystem.spec_kahn_iff.1 (hx.1 hs), fun y hy =>
    TopSystem.spec_kahn_iff.1 (hx.2 fun s hs => TopSystem.spec_kahn_iff.2 (hy hs))⟩

theorem upperScottContinuous_cons (b : X) : UpperScottContinuous (cons b) := by
  intro S hne _ x hx
  refine ⟨?_, fun y hy => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact cons_le_cons_iff.2 ⟨rfl, hx.1 hs⟩
  · obtain ⟨s, hs⟩ := hne
    obtain ⟨y, rfl, _⟩ := cons_le_iff.1 (hy ⟨s, hs, rfl⟩)
    exact cons_le_cons_iff.2 ⟨rfl, hx.2 fun t ht => (cons_le_cons_iff.1 (hy ⟨t, ht, rfl⟩)).2⟩

/-- To define a Scott continuous function it suffices to define it on non-empty sequences. -/
theorem upperScottContinuous_of_cons {f : KSeq X → KSeq Y} (h₀ : f nil = nil)
    (h : ∀ b, UpperScottContinuous fun s => f (cons b s)) : UpperScottContinuous f := by
  intro S hne hd x hx
  rcases x.eq_nil_or_cons with rfl | ⟨b, x, rfl⟩
  · have hS (s) (hs : s ∈ S) : s = nil := (hx.1 hs).antisymm (nil_le s)
    have : f '' S = {nil} := by
      obtain ⟨s, hs⟩ := hne
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨s, hs, by rw [hS s hs, h₀]⟩)
      rintro _ ⟨t, ht, rfl⟩
      rw [hS t ht, h₀]
      rfl
    rw [this, h₀]
    exact isLUB_singleton
  · let S' : Set (KSeq X) := {t | cons b t ∈ S}
    have hS (s) (hs : s ∈ S) : s = nil ∨ ∃ t ∈ S', s = cons b t := by
      rcases s.eq_nil_or_cons with rfl | ⟨c, t, rfl⟩
      · exact .inl rfl
      · obtain ⟨rfl, _⟩ := cons_le_cons_iff.1 (hx.1 hs)
        exact .inr ⟨t, hs, rfl⟩
    have hne' : S'.Nonempty := by
      by_contra h
      refine not_cons_le_nil (hx.2 fun s hs => ?_)
      rcases hS s hs with rfl | ⟨t, ht, _⟩
      · exact le_rfl
      · exact (h ⟨t, ht⟩).elim
    have hd' : DirectedOn (· ≤ ·) S' := fun s hs t ht => by
      obtain ⟨r, hr, h1, h2⟩ := hd _ hs _ ht
      obtain ⟨r, rfl, h1'⟩ := cons_le_iff.1 h1
      exact ⟨r, hr, h1', (cons_le_cons_iff.1 h2).2⟩
    have hx' : IsLUB S' x := by
      refine ⟨fun t ht => (cons_le_cons_iff.1 (hx.1 ht)).2, fun z hz => ?_⟩
      refine (cons_le_cons_iff.1 (hx.2 (show cons b z ∈ upperBounds S from fun s hs => ?_))).2
      rcases hS s hs with rfl | ⟨t, ht, rfl⟩
      · exact nil_le _
      · exact cons_le_cons_iff.2 ⟨rfl, hz ht⟩
    have H := h b hne' hd' hx'
    refine ⟨?_, fun y hy => H.2 ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rcases hS s hs with rfl | ⟨t, ht, rfl⟩
      · rw [h₀]
        exact nil_le _
      · exact H.1 ⟨t, ht, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hy ⟨_, ht, rfl⟩

/-- The functional of Example 10.5.2, for an arbitrary function `h` on symbols:
`F(g)(b :: s) = h(b) :: g(s)`. -/
def mapFunctional (h : X → Y) (g : ScottMap (KSeq X) (KSeq Y)) : ScottMap (KSeq X) (KSeq Y) :=
  ⟨fun s => match uncons s with
    | none => nil
    | some p => cons (h p.1) (g.1 p.2), upperScottContinuous_of_cons rfl fun b => by
      simp only [uncons_cons]
      exact (ScottMap.comp ⟨_, upperScottContinuous_cons (h b)⟩ g).2⟩

theorem mapFunctional_nil (h : X → Y) (g : ScottMap (KSeq X) (KSeq Y)) :
    (mapFunctional h g).1 nil = nil := rfl

theorem mapFunctional_cons (h : X → Y) (g : ScottMap (KSeq X) (KSeq Y)) (b : X) (s : KSeq X) :
    (mapFunctional h g).1 (cons b s) = cons (h b) (g.1 s) := by
  simp only [mapFunctional, uncons_cons]

theorem upperScottContinuous_mapFunctional (h : X → Y) :
    UpperScottContinuous (mapFunctional h) := by
  intro G hne hd g hg
  have hg := (ScottMap.isLUB_iff isDcpo hne hd).1 hg
  refine ScottMap.isLUB_of_pointwise fun s => ?_
  rw [Set.image_image]
  rcases s.eq_nil_or_cons with rfl | ⟨b, s, rfl⟩
  · simp only [mapFunctional_nil]
    rw [hne.image_const]
    exact isLUB_singleton
  · simp only [mapFunctional_cons]
    have := upperScottContinuous_cons (h b) (hne.image _)
      (hd.image_of_monotone (ScottMap.monotone_apply s)) (hg s)
    rwa [Set.image_image] at this

theorem take_of_fixpoint {h : X → Y} {g : ScottMap (KSeq X) (KSeq Y)}
    (hg : mapFunctional h g = g) (n : ℕ) (s : KSeq X) : (g.1 s).take n = (s.take n).map h := by
  induction n generalizing s with
  | zero =>
    rw [take_zero, take_zero, List.map_nil]
  | succ n ih =>
    rcases s.eq_nil_or_cons with rfl | ⟨b, s, rfl⟩
    · have : g.1 nil = nil := (congrArg (fun g => g.1 nil) hg).symm
      rw [this, take_nil, take_nil, List.map_nil]
    · have : g.1 (cons b s) = cons (h b) (g.1 s) :=
        (congrArg (fun g => g.1 (cons b s)) hg).symm.trans (mapFunctional_cons h g b s)
      rw [this, take_succ_cons, take_succ_cons, ih, List.map_cons]

/-- Example 10.5.2: the functional has exactly one fixpoint, and it applies `h` to each symbol. For
`h = not` on `Bool` this is the function complementing the bits of a bit stream. Its existence comes
from the fixpoint theorem, Proposition 10.2.2. -/
theorem existsUnique_mapFunctional (h : X → Y) :
    ∃! g : ScottMap (KSeq X) (KSeq Y), mapFunctional h g = g ∧
      ∀ s n, (g.1 s).take n = (s.take n).map h := by
  let _ : OrderBot (ScottMap (KSeq X) (KSeq Y)) :=
    { bot := ScottMap.const nil
      bot_le := ScottMap.isLeast_const nil_le }
  obtain ⟨g, hg, _⟩ := exists_least_fixpoint (ScottMap.isDcpo isDcpo)
    (upperScottContinuous_mapFunctional h)
  refine ⟨g, ⟨hg, fun s n => take_of_fixpoint hg n s⟩, fun g' hg' => ?_⟩
  exact Subtype.ext (funext fun s => ext_take fun n =>
    (hg'.2 s n).trans (take_of_fixpoint hg n s).symm)

end KSeq

end Recursion

end TopologyViaLogic
