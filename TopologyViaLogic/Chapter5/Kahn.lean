module

public import Mathlib.Data.List.Infix
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal
public import TopologyViaLogic.Chapter5.Locale
public import TopologyViaLogic.Chapter5.Space

/-!
# Definition 3.7.5 and Example 5.4.4: the Kahn domain

The system of finite and infinite sequences over a set `X` of symbols. The bit streams `2*ω` of
the book are the case of a two-element `X`. The frame is defined concretely, as in Definition
3.7.5; its presentation by subbasic observations `sₙ = 0`, `sₙ = 1` is in
`TopologyViaLogic.Chapter5.KahnPresentation`.
-/

@[expose] public section

open Order OrderDual

universe u

namespace TopologyViaLogic

/-- Finite lists over `X`, ordered by the prefix ordering (Definition 3.7.1). -/
structure Word (X : Type u) where
  /-- The underlying list. -/
  list : List X

/-- A finite or infinite sequence over `X`. -/
inductive KSeq (X : Type u) where
  | fin (l : List X)
  | inf (f : ℕ → X)

variable {X : Type u}

namespace Word

instance : PartialOrder (Word X) where
  le l m := l.list <+: m.list
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm := by
    rintro ⟨l⟩ ⟨m⟩ h h'
    exact congrArg _ (h.eq_of_length_le h'.length_le)

theorem le_iff {l m : Word X} : l ≤ m ↔ l.list <+: m.list := Iff.rfl

end Word

namespace KSeq

/-- The first `n` symbols, or all of them if there are fewer. -/
def take (n : ℕ) : KSeq X → List X
  | fin l => l.take n
  | inf f => (List.range n).map f

theorem take_take (s : KSeq X) {n k : ℕ} (h : n ≤ k) : (s.take k).take n = s.take n := by
  cases s with
  | fin l => simp [take, List.take_take, h]
  | inf f => simp [take, ← List.map_take, List.take_range, h]

/-- The finite list `l` is a prefix of `s`. -/
def HasPrefix (s : KSeq X) (l : Word X) : Prop := s.take l.list.length = l.list

@[simp] theorem hasPrefix_fin {l : List X} {m : Word X} :
    (fin l).HasPrefix m ↔ m.list <+: l :=
  eq_comm.trans List.prefix_iff_eq_take.symm

theorem hasPrefix_inf_map (f : ℕ → X) (n : ℕ) : (inf f).HasPrefix ⟨(List.range n).map f⟩ := by
  simp [HasPrefix, take]

theorem hasPrefix_nil (s : KSeq X) : s.HasPrefix ⟨[]⟩ := by
  cases s <;> simp [HasPrefix, take]

theorem HasPrefix.mono {s : KSeq X} {l m : Word X} (h : l ≤ m) (hm : s.HasPrefix m) :
    s.HasPrefix l := by
  rw [HasPrefix, ← s.take_take h.length_le, hm]
  exact (List.prefix_iff_eq_take.1 h).symm

theorem HasPrefix.le_of_length_le {s : KSeq X} {l m : Word X} (hl : s.HasPrefix l)
    (hm : s.HasPrefix m) (h : l.list.length ≤ m.list.length) : l ≤ m := by
  refine List.prefix_iff_eq_take.2 ?_
  have := s.take_take h
  rw [hl, hm] at this
  exact this.symm

theorem HasPrefix.le_total {s : KSeq X} {l m : Word X} (hl : s.HasPrefix l)
    (hm : s.HasPrefix m) : l ≤ m ∨ m ≤ l :=
  (Nat.le_total _ _).imp (hl.le_of_length_le hm) (hm.le_of_length_le hl)

/-- The prefix ordering on finite and infinite sequences: an infinite sequence is a prefix only
of itself. -/
def IsPrefix : KSeq X → KSeq X → Prop
  | fin l, t => t.HasPrefix ⟨l⟩
  | inf f, t => t = inf f

/-- One sequence is a prefix of another iff all of its finite prefixes are. -/
theorem isPrefix_iff {s t : KSeq X} : s.IsPrefix t ↔ ∀ l, s.HasPrefix l → t.HasPrefix l := by
  cases s with
  | fin l => exact ⟨fun h m hm => h.mono (hasPrefix_fin.1 hm), fun h => h ⟨l⟩ (by simp)⟩
  | inf f =>
    refine ⟨fun h l hl => by rw [show t = inf f from h]; exact hl, fun h => ?_⟩
    have key (n) := h _ (hasPrefix_inf_map f n)
    cases t with
    | fin m =>
      have := (hasPrefix_fin.1 (key (m.length + 1))).length_le
      rw [List.length_map, List.length_range] at this
      exact absurd this (Nat.not_succ_le_self _)
    | inf g =>
      refine congrArg inf (funext fun n => ?_)
      have := key (n + 1)
      simp only [HasPrefix, take, List.length_map, List.length_range] at this
      exact List.map_inj_left.1 this n (by simp)

/-- The empty sequence. -/
abbrev nil : KSeq X := fin []

/-- Adding a symbol at the front of a sequence, the book's `b :: s`. -/
def cons (b : X) : KSeq X → KSeq X
  | fin l => fin (b :: l)
  | inf f => inf fun n => Nat.casesOn n b f

theorem take_succ_cons (b : X) (s : KSeq X) (n : ℕ) : (cons b s).take (n + 1) = b :: s.take n := by
  cases s with
  | fin l => rfl
  | inf f => simp [cons, take, List.range_succ_eq_map, Function.comp_def]

theorem take_nil (n : ℕ) : (nil : KSeq X).take n = [] := List.take_nil

instance : PartialOrder (KSeq X) where
  le := IsPrefix
  le_refl s := isPrefix_iff.2 fun _ h => h
  le_trans _ _ _ h h' := isPrefix_iff.2 fun l hl => isPrefix_iff.1 h' l (isPrefix_iff.1 h l hl)
  le_antisymm := by
    intro s t h h'
    cases t with
    | inf g => exact h'
    | fin m =>
      cases s with
      | inf f => exact h.symm
      | fin l =>
        have h1 : l <+: m := hasPrefix_fin.1 h
        have h2 : m <+: l := hasPrefix_fin.1 h'
        exact congrArg fin (h1.eq_of_length_le h2.length_le)

theorem le_iff {s t : KSeq X} : s ≤ t ↔ ∀ l, s.HasPrefix l → t.HasPrefix l := isPrefix_iff

theorem fin_le_iff {l : Word X} {t : KSeq X} : fin l.list ≤ t ↔ t.HasPrefix l := Iff.rfl

theorem hasPrefix_cons {b c : X} {s : KSeq X} {l : List X} :
    (cons b s).HasPrefix ⟨c :: l⟩ ↔ b = c ∧ s.HasPrefix ⟨l⟩ := by
  change (cons b s).take (l.length + 1) = c :: l ↔ _
  rw [take_succ_cons, List.cons.injEq]
  exact Iff.rfl

theorem not_hasPrefix_nil {c : X} {l : List X} : ¬ (nil : KSeq X).HasPrefix ⟨c :: l⟩ := fun h => by
  have := (take_nil (X := X) _).symm.trans h
  exact List.cons_ne_nil _ _ this.symm

theorem eq_nil_or_cons (s : KSeq X) : s = nil ∨ ∃ b t, s = cons b t := by
  cases s with
  | fin l =>
    cases l with
    | nil => exact .inl rfl
    | cons b l => exact .inr ⟨b, fin l, rfl⟩
  | inf f =>
    refine .inr ⟨f 0, inf fun n => f (n + 1), congrArg inf (funext fun n => ?_)⟩
    cases n <;> rfl

theorem nil_le (s : KSeq X) : nil ≤ s := fin_le_iff.2 s.hasPrefix_nil

theorem not_cons_le_nil {b : X} {s : KSeq X} : ¬ cons b s ≤ nil := fun h =>
  not_hasPrefix_nil (le_iff.1 h ⟨[b]⟩ (hasPrefix_cons.2 ⟨rfl, s.hasPrefix_nil⟩))

theorem cons_le_cons_iff {b c : X} {s t : KSeq X} : cons b s ≤ cons c t ↔ b = c ∧ s ≤ t := by
  constructor
  · intro h
    have key (l : List X) (hl : s.HasPrefix ⟨l⟩) : c = b ∧ t.HasPrefix ⟨l⟩ :=
      hasPrefix_cons.1 (le_iff.1 h ⟨b :: l⟩ (hasPrefix_cons.2 ⟨rfl, hl⟩))
    exact ⟨(key [] s.hasPrefix_nil).1.symm, le_iff.2 fun l hl => (key l.list hl).2⟩
  · rintro ⟨rfl, h⟩
    refine le_iff.2 fun ⟨l⟩ hl => ?_
    cases l with
    | nil => exact hasPrefix_nil _
    | cons c l =>
      obtain ⟨rfl, hl'⟩ := hasPrefix_cons.1 hl
      exact hasPrefix_cons.2 ⟨rfl, le_iff.1 h ⟨l⟩ hl'⟩

theorem cons_injective {b c : X} {s t : KSeq X} (h : cons b s = cons c t) : b = c ∧ s = t :=
  ⟨(cons_le_cons_iff.1 h.le).1, (cons_le_cons_iff.1 h.le).2.antisymm (cons_le_cons_iff.1 h.ge).2⟩

theorem cons_le_iff {b : X} {s t : KSeq X} : cons b s ≤ t ↔ ∃ t', t = cons b t' ∧ s ≤ t' := by
  constructor
  · intro h
    rcases t.eq_nil_or_cons with rfl | ⟨c, t', rfl⟩
    · exact (not_cons_le_nil h).elim
    · obtain ⟨rfl, h'⟩ := cons_le_cons_iff.1 h
      exact ⟨t', rfl, h'⟩
  · rintro ⟨t', rfl, h⟩
    exact cons_le_cons_iff.2 ⟨rfl, h⟩

theorem length_take_le (s : KSeq X) (n : ℕ) : (s.take n).length ≤ n := by
  cases s with
  | fin l => exact List.length_take_le n l
  | inf f => simp [take]

theorem take_zero (s : KSeq X) : s.take 0 = [] :=
  List.length_eq_zero_iff.1 (Nat.le_zero.1 (s.length_take_le 0))

theorem ext_take {s t : KSeq X} (h : ∀ n, s.take n = t.take n) : s = t := by
  refine le_antisymm (le_iff.2 fun l hl => ?_) (le_iff.2 fun l hl => ?_)
  · exact (h _).symm.trans hl
  · exact (h _).trans hl

end KSeq

variable (X) in
/-- Definition 3.7.5. The frame of upper closed sets of finite lists. (Mathlib orders `UpperSet`
by reverse inclusion, so we use lower sets for the opposite order.) -/
def KahnFrame : Type u := LowerSet (Word X)ᵒᵈ

namespace KahnFrame

instance : Frame (KahnFrame X) := inferInstanceAs (Frame (LowerSet (Word X)ᵒᵈ))

/-- Membership of a finite list in an open. -/
def Mem (a : KahnFrame X) (l : Word X) : Prop := toDual l ∈ (show LowerSet (Word X)ᵒᵈ from a)

/-- The observation `starts l`. -/
def starts (l : Word X) : KahnFrame X := LowerSet.Iic (toDual l)

theorem le_iff {a b : KahnFrame X} : a ≤ b ↔ ∀ l, a.Mem l → b.Mem l := Iff.rfl

theorem Mem.mono {a : KahnFrame X} {l m : Word X} (h : l ≤ m) (hl : a.Mem l) : a.Mem m :=
  LowerSet.lower (show LowerSet (Word X)ᵒᵈ from a) (toDual_le_toDual.2 h) hl

@[simp] theorem mem_starts {l m : Word X} : (starts l).Mem m ↔ l ≤ m := Iff.rfl

theorem mem_top (l : Word X) : (⊤ : KahnFrame X).Mem l := trivial

theorem mem_inf {a b : KahnFrame X} {l : Word X} : (a ⊓ b).Mem l ↔ a.Mem l ∧ b.Mem l := Iff.rfl

theorem mem_sSup {S : Set (KahnFrame X)} {l : Word X} : (sSup S).Mem l ↔ ∃ a ∈ S, a.Mem l :=
  LowerSet.mem_sSup_iff

theorem starts_le_iff {l : Word X} {a : KahnFrame X} : starts l ≤ a ↔ a.Mem l :=
  ⟨fun h => h (le_refl (toDual l)), fun h _ hm => h.mono hm⟩

/-- Lemma 3.7.2 and its converse. -/
theorem starts_le_starts_iff {l m : Word X} : starts m ≤ starts l ↔ l ≤ m := starts_le_iff

/-- Proposition 3.7.3 and its converse. -/
theorem iSup_starts_le_iSup_starts_iff {L M : Set (Word X)} :
    ⨆ l ∈ L, starts l ≤ ⨆ m ∈ M, starts m ↔ ∀ l ∈ L, ∃ m ∈ M, m ≤ l := by
  rw [iSup₂_le_iff, ← sSup_image]
  refine forall₂_congr fun l _ => ?_
  rw [starts_le_iff, mem_sSup, Set.exists_mem_image]
  rfl

/-- Proposition 3.7.4. Every open is the join of the `starts l` for `l` in an upper closed set. -/
theorem eq_iSup_starts (a : KahnFrame X) : a = ⨆ l : {l // a.Mem l}, starts l.1 :=
  le_antisymm (le_iff.2 fun l hl => starts_le_iff.1 (le_iSup_of_le ⟨l, hl⟩ le_rfl))
    (iSup_le fun l => starts_le_iff.2 l.2)

theorem starts_inf_starts_eq_bot {l m : Word X} (h : ¬ l ≤ m) (h' : ¬ m ≤ l) :
    starts l ⊓ starts m = ⊥ := by
  refine le_bot_iff.1 (le_iff.2 fun k hk => ?_)
  have hk : l.list <+: k.list ∧ m.list <+: k.list := hk
  exact ((List.prefix_or_prefix_of_prefix hk.1 hk.2).elim h h').elim

end KahnFrame

open KahnFrame

variable (X) in
/-- Example 5.4.4. The Kahn domain `X*ω`: a sequence satisfies an open iff it has a prefix in
it. -/
def kahn : TopSystem.{u, u} where
  pt := KSeq X
  Ω := KahnFrame X
  sat s :=
    { toFun := fun a => ∃ l, a.Mem l ∧ s.HasPrefix l
      map_top' := eq_true ⟨⟨[]⟩, mem_top _, s.hasPrefix_nil⟩
      map_inf' := fun a b => propext <| by
        constructor
        · rintro ⟨l, hl, hs⟩
          exact ⟨⟨l, hl.1, hs⟩, ⟨l, hl.2, hs⟩⟩
        · rintro ⟨⟨l, hl, hs⟩, ⟨m, hm, hs'⟩⟩
          rcases hs.le_total hs' with h | h
          · exact ⟨m, mem_inf.2 ⟨hl.mono h, hm⟩, hs'⟩
          · exact ⟨l, mem_inf.2 ⟨hl, hm.mono h⟩, hs⟩
      map_sSup' := fun S => propext <| by
        simp only [mem_sSup, sSup_image, iSup_Prop_eq]
        exact ⟨fun ⟨l, ⟨a, ha, hl⟩, hs⟩ => ⟨a, ha, l, hl, hs⟩,
          fun ⟨a, ha, l, hl, hs⟩ => ⟨l, ⟨a, ha, hl⟩, hs⟩⟩ }

theorem kahn_sat_iff {s : KSeq X} {a : KahnFrame X} :
    (kahn X).sat s a ↔ ∃ l, a.Mem l ∧ s.HasPrefix l := Iff.rfl

theorem kahn_sat_starts {s : KSeq X} {l : Word X} :
    (kahn X).sat s (starts l) ↔ s.HasPrefix l :=
  ⟨fun ⟨_, hm, hs⟩ => hs.mono hm, fun h => ⟨l, le_refl (toDual l), h⟩⟩

/-- A finite list satisfies the opens it belongs to. -/
theorem kahn_sat_fin {l : Word X} {a : KahnFrame X} : (kahn X).sat (.fin l.list) a ↔ a.Mem l :=
  ⟨fun ⟨_, hm, hs⟩ => hm.mono (KSeq.hasPrefix_fin.1 hs), fun h =>
    ⟨l, h, KSeq.hasPrefix_fin.2 List.prefix_rfl⟩⟩

theorem isSpatial_kahn : (kahn X).IsSpatial :=
  ((TopSystem.isSpatial_tfae _).out 1 3 :).2 fun _ _ h =>
    KahnFrame.le_iff.2 fun l hl => kahn_sat_fin.1 (h (.fin l.list) (kahn_sat_fin.2 hl))

/-- The set of lists `l` with `x ⊨ starts l` is the set of prefixes of a sequence. -/
theorem exists_forall_hasPrefix_iff (x : FrameHom (KahnFrame X) Prop) :
    ∃ s : KSeq X, ∀ l, s.HasPrefix l ↔ x (starts l) := by
  have lower {l m : Word X} (h : l ≤ m) (hm : x (starts m)) : x (starts l) :=
    OrderHomClass.mono x (starts_le_starts_iff.2 h) hm
  have total {l m : Word X} (hl : x (starts l)) (hm : x (starts m)) : l ≤ m ∨ m ≤ l := by
    by_contra! h
    have : x (starts l ⊓ starts m) := by rw [map_inf]; exact ⟨hl, hm⟩
    rw [starts_inf_starts_eq_bot h.1 h.2, map_bot] at this
    exact this
  have le {l m : Word X} (hl : x (starts l)) (hm : x (starts m))
      (h : l.list.length ≤ m.list.length) : l ≤ m :=
    (total hl hm).elim id fun h' => (le_antisymm h' (by
      rw [Word.le_iff, h'.eq_of_length_le h])).ge
  have nil : x (starts ⟨[]⟩) := by
    have : starts (⟨[]⟩ : Word X) = ⊤ :=
      top_le_iff.1 (KahnFrame.le_iff.2 fun l _ => List.nil_prefix)
    rw [this, map_top]; trivial
  by_cases H : ∀ n, ∃ l : Word X, x (starts l) ∧ l.list.length = n
  · choose L hL hn using H
    let f (n : ℕ) : X := (L (n + 1)).list[n]'(by rw [hn]; exact Nat.lt_succ_self n)
    have key (n) : (List.range n).map f = (L n).list := by
      refine List.ext_getElem (by simp [hn]) fun i hi hi' => ?_
      rw [List.getElem_map, List.getElem_range]
      rw [hn] at hi'
      exact List.IsPrefix.getElem (le (hL (i + 1)) (hL n) (by rw [hn, hn]; exact hi')) _
    refine ⟨.inf f, fun l => ?_⟩
    change (List.range _).map f = l.list ↔ _
    rw [key]
    constructor
    · intro h
      have : L l.list.length = l := congrArg Word.mk h
      exact this ▸ hL _
    · intro h
      exact congrArg Word.list
        (le_antisymm (le (hL _) h (hn _).le) (le h (hL _) (hn _).ge))
  · have hne : ∃ n, ¬ ∃ l : Word X, x (starts l) ∧ l.list.length = n := not_forall.1 H
    classical
    obtain ⟨n, hn, hmin⟩ : ∃ n, (¬ ∃ l : Word X, x (starts l) ∧ l.list.length = n) ∧
        ∀ m < n, ∃ l : Word X, x (starts l) ∧ l.list.length = m :=
      ⟨Nat.find hne, Nat.find_spec hne, fun m hm => not_not.1 (Nat.find_min hne hm)⟩
    obtain _ | n := n
    · exact (hn ⟨_, nil, rfl⟩).elim
    obtain ⟨l, hl, hln⟩ := hmin n (Nat.lt_succ_self n)
    refine ⟨.fin l.list, fun m => KSeq.hasPrefix_fin.trans ⟨fun h => lower h hl, fun h => ?_⟩⟩
    refine le h hl ?_
    by_contra! hlt
    rw [hln] at hlt
    refine hn ⟨⟨m.list.take (n + 1)⟩, lower (List.take_prefix _ _) h, ?_⟩
    rw [List.length_take]
    exact min_eq_left hlt

/-- Example 5.4.4. The points of the locale of `KahnFrame X` are the finite and infinite
sequences. -/
theorem isLocalic_kahn : (kahn X).IsLocalic := by
  rw [TopSystem.isLocalic_iff_bijective]
  constructor
  · intro (s : KSeq X) (t : KSeq X) h
    have key (l) : s.HasPrefix l ↔ t.HasPrefix l :=
      kahn_sat_starts.symm.trans
        ((Iff.of_eq (DFunLike.congr_fun h (starts l))).trans kahn_sat_starts)
    exact le_antisymm (α := KSeq X) (KSeq.le_iff.2 fun l => (key l).1)
      (KSeq.le_iff.2 fun l => (key l).2)
  · intro (x : FrameHom (KahnFrame X) Prop)
    obtain ⟨s, hs⟩ := exists_forall_hasPrefix_iff x
    refine ⟨s, FrameHom.ext fun (a : KahnFrame X) => propext ?_⟩
    have e : x a ↔ ∃ l : {l // a.Mem l}, x (starts l.1) := by
      conv_lhs => rw [eq_iSup_starts a, map_iSup, iSup_Prop_eq]
    refine Iff.trans ?_ e.symm
    simp only [← hs, Subtype.exists, exists_prop]
    exact kahn_sat_iff

end TopologyViaLogic
