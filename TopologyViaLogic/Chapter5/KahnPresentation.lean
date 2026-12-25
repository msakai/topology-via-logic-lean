module

public import TopologyViaLogic.Chapter4.Presentation
public import TopologyViaLogic.Chapter5.Kahn

/-!
# Section 3.7: the frame of the Kahn domain presented by subbasic observations

The book starts from the observations `sₙ = 0` and `sₙ = 1`, subject to two laws: a bit is not read
as both 0 and 1, and a bit is read only after the previous one. It then argues that the frame they
present is the frame `Ω2*ω` of upper closed sets of finite lists, which Definition 3.7.5 takes as
the definition. `isPresentedBy_kahnRel` proves this for an arbitrary set `X` of symbols, and
`existsUnique_kahnFrame_bool` states the universal property for bits, with the laws in the form
given in the book. The book numbers the bits from 1, we from 0.
-/

@[expose] public section

open Order

universe u v

namespace TopologyViaLogic

open KahnFrame

variable {X : Type u} {B : Type v} [Frame B]

variable (X) in
/-- The laws (*) and (†) of Section 3.7. The generator `(n, b)` says that the symbol number `n` has
been read, and that it is `b`. -/
inductive KahnRel : FreeFrame (ℕ × X) → FreeFrame (ℕ × X) → Prop
  | consistent (n : ℕ) {b c : X} (h : b ≠ c) : KahnRel (.of (n, b) ⊓ .of (n, c)) ⊥
  | ordered (n : ℕ) : KahnRel (⨆ b, .of (n + 1, b)) (⨆ b, .of (n, b))

theorem validates_kahnRel_iff {φ : ℕ × X → B} : Validates (KahnRel X) φ ↔
    (∀ n b c, b ≠ c → φ (n, b) ⊓ φ (n, c) = ⊥) ∧ ∀ n, ⨆ b, φ (n + 1, b) ≤ ⨆ b, φ (n, b) := by
  constructor
  · exact fun h => ⟨fun n b c hbc => by simpa using h _ _ (.consistent n hbc),
      fun n => by simpa only [map_iSup, FreeFrame.lift_of] using h _ _ (.ordered n)⟩
  · rintro ⟨h, h'⟩ _ _ (⟨n, hbc⟩ | ⟨n⟩)
    · simp [h n _ _ hbc]
    · simpa only [map_iSup, FreeFrame.lift_of] using h' n

/-- For bits, these are the laws as stated in the book. -/
theorem validates_kahnRel_bool_iff {φ : ℕ × Bool → B} : Validates (KahnRel Bool) φ ↔
    (∀ n, φ (n, false) ⊓ φ (n, true) = ⊥) ∧
      ∀ n, φ (n + 1, false) ⊔ φ (n + 1, true) ≤ φ (n, false) ⊔ φ (n, true) := by
  rw [validates_kahnRel_iff]
  simp only [iSup_bool_eq, sup_comm (φ (_, true))]
  refine and_congr_left fun _ => forall_congr' fun n => ⟨fun h => h _ _ Bool.false_ne_true, ?_⟩
  rintro h (_ | _) (_ | _) hbc
  exacts [(hbc rfl).elim, h, (inf_comm _ _).trans h, (hbc rfl).elim]

/-- The interpretation of `sₙ = b` in the frame of upper closed sets: the lists that have `b` at
position `n`. -/
def KahnFrame.symbol (g : ℕ × X) : KahnFrame X :=
  (LowerSet.mk {l | (OrderDual.ofDual l).list[g.1]? = some g.2} fun l m hml hl => by
    obtain ⟨r, hr⟩ : (OrderDual.ofDual l).list <+: (OrderDual.ofDual m).list := hml
    have hl : (OrderDual.ofDual l).list[g.1]? = some g.2 := hl
    change (OrderDual.ofDual m).list[g.1]? = some g.2
    rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1, hl] :
      LowerSet (Word X)ᵒᵈ)

theorem KahnFrame.mem_symbol {g : ℕ × X} {l : Word X} :
    (symbol g).Mem l ↔ l.list[g.1]? = some g.2 := Iff.rfl

theorem KahnFrame.mem_iSup {ι : Sort*} {a : ι → KahnFrame X} {l : Word X} :
    (⨆ i, a i).Mem l ↔ ∃ i, (a i).Mem l := by
  refine mem_sSup.trans ⟨?_, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, h⟩
  exact ⟨i, h⟩

/-- The laws hold in the frame of upper closed sets. -/
theorem validates_symbol : Validates (KahnRel X) KahnFrame.symbol := by
  refine validates_kahnRel_iff.2 ⟨fun n b c hbc => ?_, fun n => ?_⟩
  · refine le_bot_iff.1 (KahnFrame.le_iff.2 fun l hl => ?_)
    have hl : l.list[n]? = some b ∧ l.list[n]? = some c := hl
    exact (hbc (Option.some.inj (hl.1.symm.trans hl.2))).elim
  · refine KahnFrame.le_iff.2 fun l hl => ?_
    obtain ⟨b, hb⟩ := KahnFrame.mem_iSup.1 hl
    have hb : l.list[n + 1]? = some b := hb
    have hn := (Nat.lt_succ_self n).trans (List.getElem?_eq_some_iff.1 hb).1
    exact KahnFrame.mem_iSup.2 ⟨_, List.getElem?_eq_getElem hn⟩

section Starts

/-- Two lists that are not comparable differ at some position. -/
theorem Word.exists_ne {l m : Word X} (h : ¬ l ≤ m) (h' : ¬ m ≤ l) :
    ∃ (n : ℕ) (b c : X), l.list[n]? = some b ∧ m.list[n]? = some c ∧ b ≠ c := by
  by_contra! H
  have key {l m : Word X} (hlen : l.list.length ≤ m.list.length)
      (H : ∀ (n : ℕ) (b c : X), l.list[n]? = some b → m.list[n]? = some c → b = c) : l ≤ m := by
    refine List.prefix_iff_getElem?.2 fun i hi => ?_
    have hi' := List.getElem?_eq_getElem (hi.trans_le hlen)
    rw [hi', H i _ _ (List.getElem?_eq_getElem hi) hi']
  rcases Nat.le_total l.list.length m.list.length with hlen | hlen
  · exact h (key hlen H)
  · exact h' (key hlen fun n b c hb hc => (H n c b hc hb).symm)

/-- The finite meet `s₀ = l₀ ∧ s₁ = l₁ ∧ …` that defines `starts l`, for an interpretation `φ` of
the generators. -/
def startsOf (φ : ℕ × X → B) (l : Word X) : B :=
  Finset.univ.inf fun i : Fin l.list.length => φ (i, l.list[i])

variable {φ : ℕ × X → B}

theorem le_startsOf_iff {l : Word X} {a : B} :
    a ≤ startsOf φ l ↔ ∀ n b, l.list[n]? = some b → a ≤ φ (n, b) := by
  refine Finset.le_inf_iff.trans ⟨fun h n b hb => ?_, fun h i _ =>
    h i _ (List.getElem?_eq_getElem i.2)⟩
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact h ⟨n, hn⟩ (Finset.mem_univ _)

theorem startsOf_le {l : Word X} {n : ℕ} {b : X} (h : l.list[n]? = some b) :
    startsOf φ l ≤ φ (n, b) := le_startsOf_iff.1 le_rfl n b h

/-- Lemma 3.7.2, from the laws of frames. -/
theorem startsOf_anti {l m : Word X} (h : l ≤ m) : startsOf φ m ≤ startsOf φ l :=
  le_startsOf_iff.2 fun _ _ hb => startsOf_le (Mem.mono (a := symbol (_, _)) h hb)

theorem startsOf_nil : startsOf φ ⟨[]⟩ = ⊤ :=
  top_le_iff.1 (le_startsOf_iff.2 fun _ _ h => by cases h)

theorem startsOf_inf_eq_bot (h : Validates (KahnRel X) φ) {l m : Word X} (hl : ¬ l ≤ m)
    (hm : ¬ m ≤ l) : startsOf φ l ⊓ startsOf φ m = ⊥ := by
  obtain ⟨n, b, c, hb, hc, hbc⟩ := Word.exists_ne hl hm
  exact le_bot_iff.1 ((inf_le_inf (startsOf_le hb) (startsOf_le hc)).trans_eq
    ((validates_kahnRel_iff.1 h).1 n b c hbc))

/-- By the law (†), `sₙ = b` is the join of the `starts l` for the lists `l` with `b` at position
`n`. -/
theorem eq_iSup_startsOf (h : Validates (KahnRel X) φ) (n : ℕ) (b : X) :
    φ (n, b) = ⨆ l : {l : Word X // l.list[n]? = some b}, startsOf φ l.1 := by
  refine le_antisymm ?_ (iSup_le fun l => startsOf_le l.2)
  induction n generalizing b with
  | zero =>
    refine le_iSup_of_le ⟨⟨[b]⟩, rfl⟩ (le_startsOf_iff.2 fun n c hc => ?_)
    obtain _ | n := n
    · obtain rfl : b = c := Option.some.inj hc
      exact le_rfl
    · cases hc
  | succ n ih =>
    have h1 : φ (n + 1, b) ≤ ⨆ c, φ (n, c) :=
      (le_iSup (fun b => φ (n + 1, b)) b).trans ((validates_kahnRel_iff.1 h).2 n)
    rw [← inf_eq_left.2 h1, inf_iSup_eq]
    refine iSup_le fun c => (inf_le_inf_left _ (ih c)).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun ⟨l, hl⟩ => ?_
    have hn := (List.getElem?_eq_some_iff.1 hl).1
    have hlen : (l.list.take (n + 1)).length = n + 1 := by
      rw [List.length_take]
      exact min_eq_left hn
    refine le_iSup_of_le ⟨⟨l.list.take (n + 1) ++ [b]⟩, ?_⟩ (le_startsOf_iff.2 fun k d hd => ?_)
    · change (l.list.take (n + 1) ++ [b])[n + 1]? = some b
      rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
      rfl
    · have hd : (l.list.take (n + 1) ++ [b])[k]? = some d := hd
      rcases lt_trichotomy k (n + 1) with hk | rfl | hk
      · rw [List.getElem?_append_left (hk.trans_eq hlen.symm), List.getElem?_take_of_lt hk] at hd
        exact inf_le_right.trans (startsOf_le hd)
      · rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self] at hd
        obtain rfl : b = d := Option.some.inj hd
        exact inf_le_left
      · have := (List.getElem?_eq_some_iff.1 hd).1
        rw [List.length_append, hlen] at this
        exact absurd this (Nat.not_lt.2 hk)

/-- The homomorphism out of the frame of upper closed sets given by an interpretation of the
generators that satisfies the laws. -/
def kahnLift (φ : ℕ × X → B) (h : Validates (KahnRel X) φ) : FrameHom (KahnFrame X) B where
  toFun a := ⨆ l : {l // a.Mem l}, startsOf φ l.1
  map_top' := top_le_iff.1 (le_iSup_of_le ⟨⟨[]⟩, mem_top _⟩ startsOf_nil.ge)
  map_inf' a b := by
    refine le_antisymm (iSup_le fun l => le_inf (le_iSup_of_le ⟨l.1, l.2.1⟩ le_rfl)
      (le_iSup_of_le ⟨l.1, l.2.2⟩ le_rfl)) ?_
    rw [iSup_inf_iSup]
    refine iSup_le fun ⟨⟨l, hl⟩, ⟨m, hm⟩⟩ => ?_
    by_cases hlm : l ≤ m
    · exact inf_le_right.trans (le_iSup_of_le ⟨m, mem_inf.2 ⟨hl.mono hlm, hm⟩⟩ le_rfl)
    by_cases hml : m ≤ l
    · exact inf_le_left.trans (le_iSup_of_le ⟨l, mem_inf.2 ⟨hl, hm.mono hml⟩⟩ le_rfl)
    exact (startsOf_inf_eq_bot h hlm hml).trans_le bot_le
  map_sSup' S := by
    refine le_antisymm (iSup_le fun ⟨l, hl⟩ => ?_) (sSup_le ?_)
    · obtain ⟨a, ha, hl⟩ := mem_sSup.1 hl
      exact le_sSup_of_le ⟨a, ha, rfl⟩ (le_iSup_of_le ⟨l, hl⟩ le_rfl)
    · rintro _ ⟨a, ha, rfl⟩
      exact iSup_le fun l => le_iSup_of_le ⟨l.1, mem_sSup.2 ⟨a, ha, l.2⟩⟩ le_rfl

theorem kahnLift_symbol (h : Validates (KahnRel X) φ) (g : ℕ × X) :
    kahnLift φ h (symbol g) = φ g := (eq_iSup_startsOf h g.1 g.2).symm

/-- In the frame of upper closed sets, the finite meet is the principal upper set `starts l`. -/
theorem startsOf_symbol (l : Word X) : startsOf symbol l = starts l := by
  refine le_antisymm (KahnFrame.le_iff.2 fun m hm => ?_)
    (le_startsOf_iff.2 fun n b hb => starts_le_iff.2 hb)
  have hm (n b) (hb : l.list[n]? = some b) : m.list[n]? = some b :=
    le_startsOf_iff.1 (starts_le_iff.2 hm) n b hb (le_refl (OrderDual.toDual m))
  exact List.prefix_iff_getElem?.2 fun i hi => hm i _ (List.getElem?_eq_getElem hi)

end Starts

theorem map_startsOf {C : Type*} [Frame C] (f : FrameHom B C) (φ : ℕ × X → B) (l : Word X) :
    f (startsOf φ l) = startsOf (fun g => f (φ g)) l := map_finset_inf f _ _

/-- Section 3.7: the frame of upper closed sets of finite lists is presented by the observations
`sₙ = b`, subject to the laws (*) and (†). -/
theorem isPresentedBy_kahnRel : IsPresentedBy (KahnRel X) (symbol : ℕ × X → KahnFrame X) := by
  let ψ := kahnLift (Fr.of (KahnRel X)) Fr.validates_of
  have h1 : ψ.comp (Fr.lift symbol validates_symbol) = .id _ := Fr.hom_ext fun g =>
    (congrArg ψ (Fr.lift_of _ _ g)).trans (kahnLift_symbol _ g)
  have h2 (a : KahnFrame X) : Fr.lift symbol validates_symbol (ψ a) = a := by
    refine (map_iSup _ _).trans (Eq.trans (iSup_congr fun l => ?_) (eq_iSup_starts a).symm)
    rw [map_startsOf]
    simp only [Fr.lift_of]
    exact startsOf_symbol l.1
  exact ⟨validates_symbol, Function.bijective_iff_has_inverse.2
    ⟨ψ, DFunLike.congr_fun h1, h2⟩⟩

/-- The same for bits, as a universal property, with the laws in the form given in the book. -/
theorem existsUnique_kahnFrame_bool (φ : ℕ × Bool → B)
    (h : ∀ n, φ (n, false) ⊓ φ (n, true) = ⊥)
    (h' : ∀ n, φ (n + 1, false) ⊔ φ (n + 1, true) ≤ φ (n, false) ⊔ φ (n, true)) :
    ∃! f : FrameHom (KahnFrame Bool) B, ∀ g, f (symbol g) = φ g :=
  isPresentedBy_kahnRel.existsUnique_lift φ (validates_kahnRel_bool_iff.2 ⟨h, h'⟩)

/-- The first example of a computation in Section 3.7: to have read `s₂ = 0` is to have read the
first bit too. -/
theorem symbol_one_false : (symbol (1, false) : KahnFrame Bool) =
    symbol (0, false) ⊓ symbol (1, false) ⊔ symbol (0, true) ⊓ symbol (1, false) := by
  have h := (validates_kahnRel_bool_iff.1 validates_symbol).2 0
  rw [← inf_sup_right]
  exact (inf_eq_right.2 (le_sup_left.trans h)).symm

/-- A sequence satisfies `sₙ = b` iff it has `b` at position `n`. -/
theorem kahn_sat_symbol {s : KSeq X} {n : ℕ} {b : X} :
    (kahn X).sat s (symbol (n, b)) ↔ (s.take (n + 1))[n]? = some b := by
  constructor
  · rintro ⟨l, hl, hs⟩
    have hl : l.list[n]? = some b := hl
    have hn : n + 1 ≤ l.list.length := (List.getElem?_eq_some_iff.1 hl).1
    have hs : s.take l.list.length = l.list := hs
    rw [← s.take_take hn, hs, List.getElem?_take_of_lt (Nat.lt_succ_self n), hl]
  · intro h
    refine ⟨⟨s.take (n + 1)⟩, h, ?_⟩
    have h1 : n + 1 ≤ (s.take (n + 1)).length := (List.getElem?_eq_some_iff.1 h).1
    have h2 : (s.take (n + 1)).length ≤ n + 1 := by
      cases s <;> simp [KSeq.take]
    exact congrArg s.take (le_antisymm h2 h1)

end TopologyViaLogic
