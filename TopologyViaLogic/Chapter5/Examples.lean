module

public import TopologyViaLogic.Chapter4.Presentation
public import TopologyViaLogic.Chapter5.Kahn

/-!
# Sections 5.1 and 5.2: examples of topological systems and continuous maps

* Example 5.1.2: a set of streams, with the opens of the Kahn domain.
* Example 5.1.3: programs that generate streams. A program is seen as a black box that emits more
  and more output, and an open is satisfied if it is verified at some stage of the run. We use a
  small language with sequencing and infinite loops.
* Example 5.1.4: the same programs, with the frame in which bits are read independently. It makes
  distinctions that no program can show.
* Example 5.1.5: the frame in which every bit is eventually read does not work for programs.
* Example 5.2.2: complementing the bits of a stream is a continuous map.

Example 5.1.6 is `TopSystem.ofSpace`. The book numbers the bits of a stream from 1, we from 0.
-/

@[expose] public section

open Order

universe u v w

namespace TopologyViaLogic

open KahnFrame

section Streams

variable {X : Type u}

/-- Example 5.1.2. A set of streams, with the opens of the Kahn domain. -/
def streamSystem (S : Set (KSeq X)) : TopSystem.{u, u} :=
  ⟨S, KahnFrame X, fun s => (kahn X).sat s.1⟩

theorem streamSystem_sat_starts {S : Set (KSeq X)} (s : S) (l : Word X) :
    (streamSystem S).sat s (starts l) ↔ s.1.HasPrefix l := kahn_sat_starts

theorem streamSystem_sat_iSup {S : Set (KSeq X)} (s : S) (L : Set (Word X)) :
    (streamSystem S).sat s (⨆ l ∈ L, starts l : KahnFrame X) ↔
      ∃ l ∈ L, (streamSystem S).sat s (starts l) := by
  refine (Iff.of_eq (map_iSup₂ ((kahn X).sat s.1) _)).trans ?_
  simp only [iSup_Prop_eq, exists_prop]
  exact Iff.rfl

end Streams

/-- Black boxes that emit symbols one after another: `out p t` is what the box `p` has emitted by
time `t`. -/
structure BlackBox (P : Type v) (X : Type u) where
  /-- The output up to a given time. -/
  out : P → ℕ → Word X
  mono : ∀ p, Monotone (out p)

namespace BlackBox

variable {P : Type v} {X : Type u} (B : BlackBox P X)

/-- Example 5.1.3. The points are the black boxes, and the opens are finite observations of their
output at run time. -/
def system : TopSystem.{v, u} where
  pt := P
  Ω := KahnFrame X
  sat p :=
    { toFun := fun a => ∃ t, a.Mem (B.out p t)
      map_top' := eq_true ⟨0, mem_top _⟩
      map_inf' := fun a b => propext
        ⟨fun ⟨t, h⟩ => ⟨⟨t, h.1⟩, ⟨t, h.2⟩⟩, fun ⟨⟨t, h⟩, ⟨t', h'⟩⟩ => ⟨max t t', mem_inf.2
          ⟨h.mono (B.mono p (le_max_left _ _)), h'.mono (B.mono p (le_max_right _ _))⟩⟩⟩
      map_sSup' := fun S => propext <| by
        simp only [mem_sSup, sSup_image, iSup_Prop_eq, exists_prop]
        exact ⟨fun ⟨t, a, ha, h⟩ => ⟨a, ha, t, h⟩, fun ⟨a, ha, t, h⟩ => ⟨t, a, ha, h⟩⟩ }

theorem system_sat_iff {p : P} {a : KahnFrame X} :
    B.system.sat p a ↔ ∃ t, a.Mem (B.out p t) := Iff.rfl

theorem system_sat_starts {p : P} {l : Word X} :
    B.system.sat p (starts l) ↔ ∃ t, l ≤ B.out p t := Iff.rfl

/-- Every black box generates a finite or infinite stream, and the opens it satisfies are those of
its stream. -/
theorem existsUnique_stream (p : P) :
    ∃! s : KSeq X, ∀ a : KahnFrame X, B.system.sat p a ↔ (kahn X).sat s a := by
  have h := TopSystem.isLocalic_iff_bijective.1 (isLocalic_kahn (X := X))
  let x : FrameHom (KahnFrame X) Prop := B.system.sat p
  obtain ⟨s, hs⟩ := h.2 x
  exact ⟨s, fun a => Iff.of_eq (DFunLike.congr_fun hs a).symm, fun t ht =>
    h.1 ((FrameHom.ext fun a => propext (ht a).symm).trans hs.symm)⟩

/-- At some time, the `n`th symbol has been emitted, and it is `b`. -/
def Reads (p : P) (n : ℕ) (b : X) : Prop := ∃ t, (B.out p t).list[n]? = some b

variable {B} in
theorem Reads.unique {p : P} {n : ℕ} {b c : X} (hb : B.Reads p n b) (hc : B.Reads p n c) :
    b = c := by
  obtain ⟨t, hb⟩ := hb
  obtain ⟨t', hc⟩ := hc
  have key {i j : ℕ} {d : X} (hij : i ≤ j) (h : (B.out p i).list[n]? = some d) :
      (B.out p j).list[n]? = some d := by
    obtain ⟨m, hm⟩ := B.mono p hij
    rw [← hm, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  exact Option.some.inj ((key (le_max_left t t') hb).symm.trans (key (le_max_right t t') hc))

/-- A symbol is emitted only after its predecessors. -/
theorem Reads.exists_of_le {p : P} {n k : ℕ} {b : X} (hb : B.Reads p n b) (hk : k ≤ n) :
    ∃ c, B.Reads p k c := by
  obtain ⟨t, hb⟩ := hb
  have := hk.trans_lt (List.getElem?_eq_some_iff.1 hb).1
  exact ⟨_, t, List.getElem?_eq_getElem this⟩

end BlackBox

section Programs

/-- A small language of programs that output bits. -/
inductive Program where
  /-- Do nothing. -/
  | skip
  /-- `output b` -/
  | output (b : Bool)
  /-- `p; q` -/
  | seq (p q : Program)
  /-- `while true do p od` -/
  | forever (p : Program)

namespace Program

/-- One step of execution. The state is the list of the programs that are still to be run. -/
def step : List Program → List Program
  | [] => []
  | skip :: k => k
  | output _ :: k => k
  | seq p q :: k => p :: q :: k
  | forever p :: k => p :: forever p :: k

/-- The output of one step. -/
def emit : List Program → List Bool
  | output b :: _ => [b]
  | _ => []

/-- The output of the first `t` steps. -/
def run : ℕ → List Program → List Bool
  | 0, _ => []
  | t + 1, k => emit k ++ run t (step k)

/-- The program finishes after finitely many steps. -/
def Halts (p : Program) : Prop := ∃ t, step^[t] [p] = []

theorem run_prefix_succ (t : ℕ) (k : List Program) : run t k <+: run (t + 1) k := by
  induction t generalizing k with
  | zero => exact List.nil_prefix
  | succ t ih => exact (List.prefix_append_right_inj _).2 (ih _)

/-- Programs, as black boxes. -/
def box : BlackBox Program Bool where
  out p t := ⟨run t [p]⟩
  mono p := monotone_nat_of_le_succ fun t => run_prefix_succ t [p]

/-- `while true do output 0; output 1 od` -/
def alternating : Program := forever (seq (output false) (output true))

/-- Example 5.1.3: the alternating program satisfies `starts 01010`. -/
theorem alternating_sat :
    box.system.sat alternating (starts ⟨[false, true, false, true, false]⟩) :=
  box.system_sat_starts.2 ⟨14, List.prefix_iff_eq_take.2 rfl⟩

/-- `while true do skip od`, an infinite, unproductive loop. -/
def idle : Program := forever skip

theorem step_idle (t : ℕ) : step^[t] [idle] = [idle] ∨ step^[t] [idle] = [skip, idle] := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    exacts [.inr rfl, .inl rfl]

theorem run_idle (t : ℕ) : run t [idle] = [] ∧ run t [skip, idle] = [] := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih => exact ⟨ih.2, ih.1⟩

theorem run_nil (t : ℕ) : run t [] = [] := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- `output 0`, as a program that then stops. -/
def zeroStop : Program := output false

/-- `output 0; while true do skip od` -/
def zeroIdle : Program := seq (output false) idle

theorem halts_zeroStop : zeroStop.Halts := ⟨1, rfl⟩

theorem not_halts_zeroIdle : ¬ zeroIdle.Halts := by
  rintro ⟨_ | _ | t, h⟩
  · cases h
  · cases h
  · have h : step^[t] [idle] = [] := h
    rcases step_idle t with h' | h' <;> rw [h'] at h <;> cases h

/-- Example 5.1.3: a program that stops and one that goes into an unproductive loop satisfy the
same opens. -/
theorem zeroStop_sat_iff (a : KahnFrame Bool) :
    box.system.sat zeroStop a ↔ box.system.sat zeroIdle a := by
  have h (t : ℕ) : run (t + 1) [zeroStop] = [false] := congrArg (false :: ·) (run_nil t)
  have h' (t : ℕ) : run (t + 2) [zeroIdle] = [false] := congrArg (false :: ·) (run_idle t).1
  have key (p : Program) (t : ℕ) (hp : run t [p] = [false]) (hle : ∀ i, run i [p] <+: [false]) :
      box.system.sat p a ↔ a.Mem ⟨[false]⟩ :=
    ⟨fun ⟨i, hi⟩ => hi.mono (hle i), fun ha => ⟨t, by rw [← hp] at ha; exact ha⟩⟩
  refine (key _ 1 (h 0) fun i => ?_).trans (key _ 2 (h' 0) fun i => ?_).symm
  · obtain _ | i := i
    · exact List.nil_prefix
    · rw [h]
  · obtain _ | _ | i := i
    · exact List.nil_prefix
    · exact List.nil_prefix
    · rw [h']

/-- Example 5.1.3: the programs contain more information than can be observed: some programs
satisfy the same opens although only one of them stops. -/
theorem exists_indistinguishable : ∃ p q : Program,
    (∀ a, box.system.sat p a ↔ box.system.sat q a) ∧ p.Halts ∧ ¬ q.Halts :=
  ⟨zeroStop, zeroIdle, zeroStop_sat_iff, halts_zeroStop, not_halts_zeroIdle⟩

/-- Hence the system of programs is not localic. -/
theorem not_isLocalic_system : ¬ box.system.IsLocalic := fun h => by
  have : zeroStop = zeroIdle := (TopSystem.isLocalic_iff_bijective.1 h).1
    (FrameHom.ext fun a => propext (zeroStop_sat_iff a))
  cases this

end Program

end Programs

section Bits

variable {A : Type w} [Frame A]

/-- The relation saying that a bit is not both 0 and 1. The generator `(n, b)` says that bit
`n` has been read as `b`. -/
inductive ReadRel : FreeFrame (ℕ × Bool) → FreeFrame (ℕ × Bool) → Prop
  | consistent (n : ℕ) : ReadRel (.of (n, false) ⊓ .of (n, true)) ⊥

/-- The relations of Definition 3.7.6: moreover, every bit is 0 or 1. -/
inductive TotalRel : FreeFrame (ℕ × Bool) → FreeFrame (ℕ × Bool) → Prop
  | consistent (n : ℕ) : TotalRel (.of (n, false) ⊓ .of (n, true)) ⊥
  | total (n : ℕ) : TotalRel ⊤ (.of (n, false) ⊔ .of (n, true))

theorem validates_readRel_iff {φ : ℕ × Bool → A} :
    Validates ReadRel φ ↔ ∀ n, φ (n, false) ⊓ φ (n, true) = ⊥ := by
  constructor
  · exact fun h n => by simpa using h _ _ (.consistent n)
  · rintro h _ _ ⟨n⟩
    simp [h]

theorem validates_totalRel_iff {φ : ℕ × Bool → A} :
    Validates TotalRel φ ↔
      (∀ n, φ (n, false) ⊓ φ (n, true) = ⊥) ∧ ∀ n, φ (n, false) ⊔ φ (n, true) = ⊤ := by
  constructor
  · exact fun h => ⟨fun n => by simpa using h _ _ (.consistent n),
      fun n => by simpa using h _ _ (.total n)⟩
  · rintro ⟨h, h'⟩ _ _ (⟨n⟩ | ⟨n⟩)
    · simp [h]
    · simp [h']

/-- The larger frame of Section 3.7, in which different bits are read independently. -/
abbrev IndependentBits : Type := Fr ReadRel

/-- Definition 3.7.6. The frame `Ω2^ω`, in which every bit is read sooner or later. -/
abbrev TotalBits : Type := Fr TotalRel

/-- `sₙ = b`, in the frame of independent bits. -/
def IndependentBits.bit (n : ℕ) (b : Bool) : IndependentBits := Fr.of ReadRel (n, b)

/-- `sₙ = b`, in `Ω2^ω`. -/
def TotalBits.bit (n : ℕ) (b : Bool) : TotalBits := Fr.of TotalRel (n, b)

/-- `s₂ = 0`, and the open which says that also the first bit has been read, are different when
bits are read independently. -/
theorem IndependentBits.bit_ne : bit 1 false ≠
    bit 0 false ⊓ bit 1 false ⊔ bit 0 true ⊓ bit 1 false := fun h => by
  let x : FrameHom IndependentBits Prop := Fr.lift (fun g => g = (1, false)) <|
    validates_readRel_iff.2 fun n => by simp
  have hx (n : ℕ) (b : Bool) : x (bit n b) ↔ (n, b) = (1, false) := Iff.of_eq (Fr.lift_of _ _ _)
  have h1 : x (bit 1 false) := (hx _ _).2 rfl
  rw [h, map_sup, map_inf, map_inf] at h1
  rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
  · cases (hx _ _).1 h
  · cases (hx _ _).1 h

namespace BlackBox

variable {P : Type v} (B : BlackBox P Bool)

theorem validates_reads (p : P) : Validates ReadRel fun g => B.Reads p g.1 g.2 :=
  validates_readRel_iff.2 fun _ => eq_false fun h => Bool.false_ne_true (h.1.unique h.2)

/-- Example 5.1.4. Black boxes, with the opens of the frame of independent bits. -/
def independentSystem : TopSystem.{v, 0} where
  pt := P
  Ω := IndependentBits
  sat p := Fr.lift (fun g => B.Reads p g.1 g.2) (B.validates_reads p)

theorem independentSystem_sat_bit {p : P} {n : ℕ} {b : Bool} :
    B.independentSystem.sat p (.bit n b) ↔ B.Reads p n b :=
  Iff.of_eq (Fr.lift_of _ (B.validates_reads p) (n, b))

/-- Example 5.1.4: no black box shows the difference between the two opens. -/
theorem independentSystem_sat_iff (p : P) : B.independentSystem.sat p (.bit 1 false) ↔
    B.independentSystem.sat p
      (.bit 0 false ⊓ .bit 1 false ⊔ .bit 0 true ⊓ .bit 1 false : IndependentBits) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (B.independentSystem_sat_bit.1 h).exists_of_le B (Nat.zero_le 1)
    have hc := B.independentSystem_sat_bit.2 hc
    cases c
    · exact TopSystem.sat_mono (le_sup_left (α := IndependentBits)) (TopSystem.sat_inf.2 ⟨hc, h⟩)
    · exact TopSystem.sat_mono (le_sup_right (α := IndependentBits)) (TopSystem.sat_inf.2 ⟨hc, h⟩)
  · exact TopSystem.sat_mono (sup_le (α := IndependentBits) inf_le_right inf_le_right)

/-- Example 5.1.4: the frame makes distinctions that cannot be observed. In other words, the
system is not spatial. -/
theorem not_isSpatial_independentSystem : ¬ B.independentSystem.IsSpatial := fun h =>
  IndependentBits.bit_ne
    (((TopSystem.isSpatial_tfae _).out 1 2 :).1 h _ _ B.independentSystem_sat_iff)

/-- Example 5.1.5: satisfaction can be defined on `Ω2^ω` for a black box only if it emits infinitely
many bits. -/
theorem exists_totalBits_sat_iff (p : P) :
    (∃ x : FrameHom TotalBits Prop, ∀ n b, x (.bit n b) ↔ B.Reads p n b) ↔
      ∀ n, ∃ b, B.Reads p n b := by
  constructor
  · rintro ⟨x, hx⟩ n
    have h : x (.bit n false ⊔ .bit n true) := by
      have : TotalBits.bit n false ⊔ TotalBits.bit n true = ⊤ :=
        (validates_totalRel_iff.1 (Fr.validates_of (R := TotalRel))).2 n
      rw [this, map_top]
      trivial
    rw [map_sup] at h
    exact h.elim (fun h => ⟨_, (hx _ _).1 h⟩) fun h => ⟨_, (hx _ _).1 h⟩
  · intro h
    refine ⟨Fr.lift (fun g => B.Reads p g.1 g.2) (validates_totalRel_iff.2 ⟨fun _ =>
      eq_false fun h => Bool.false_ne_true (h.1.unique h.2), fun n => eq_true ?_⟩),
      fun n b => Iff.of_eq (Fr.lift_of _ _ _)⟩
    obtain ⟨b, hb⟩ := h n
    cases b
    · exact .inl hb
    · exact .inr hb

end BlackBox

/-- The unproductive loop does not emit any bit. -/
theorem Program.not_reads_idle (n : ℕ) (b : Bool) : ¬ box.Reads idle n b := by
  rintro ⟨t, h⟩
  have h : (run t [idle])[n]? = some b := h
  rw [(run_idle t).1] at h
  cases h

/-- Example 5.1.5: programs do not form a topological system with the frame `Ω2^ω`. -/
theorem Program.not_exists_totalBits_sat : ¬ ∃ sat : Program → FrameHom TotalBits Prop,
    ∀ p n b, sat p (.bit n b) ↔ box.Reads p n b := fun ⟨sat, h⟩ =>
  let ⟨b, hb⟩ := (box.exists_totalBits_sat_iff idle).1 ⟨sat idle, h idle⟩ 0
  not_reads_idle 0 b hb

end Bits

section Complement

variable {X : Type u} {Y : Type v}

/-- Apply a function to each symbol of a finite list. -/
def Word.map (h : X → Y) (l : Word X) : Word Y := ⟨l.list.map h⟩

theorem Word.map_mono (h : X → Y) : Monotone (Word.map h) := fun _ _ hlm => List.IsPrefix.map h hlm

namespace KSeq

/-- Apply a function to each symbol of a sequence. -/
def map (h : X → Y) : KSeq X → KSeq Y
  | fin l => fin (l.map h)
  | inf f => inf (h ∘ f)

theorem take_map (h : X → Y) (s : KSeq X) (n : ℕ) : (s.map h).take n = (s.take n).map h := by
  cases s with
  | fin l => exact List.map_take.symm
  | inf f => exact List.map_map.symm

theorem map_nil (h : X → Y) : (nil : KSeq X).map h = nil := rfl

/-- The recursive definition of the function. -/
theorem map_cons (h : X → Y) (b : X) (s : KSeq X) : (cons b s).map h = cons (h b) (s.map h) := by
  cases s with
  | fin l => rfl
  | inf f => exact congrArg inf (funext fun n => by cases n <;> rfl)

theorem HasPrefix.map (h : X → Y) {s : KSeq X} {l : Word X} (hl : s.HasPrefix l) :
    (s.map h).HasPrefix (l.map h) := by
  change (s.map h).take (l.list.map h).length = l.list.map h
  rw [List.length_map, take_map, show s.take l.list.length = l.list from hl]

/-- The prefixes of `s.map h` are the images of the prefixes of `s`. -/
theorem hasPrefix_map_iff (h : X → Y) {s : KSeq X} {m : Word Y} :
    (s.map h).HasPrefix m ↔ ∃ l, s.HasPrefix l ∧ l.map h = m := by
  refine ⟨fun hm => ?_, fun ⟨l, hl, e⟩ => e ▸ hl.map h⟩
  have hm : (s.map h).take m.list.length = m.list := hm
  have e : (s.take m.list.length).map h = m.list := (take_map h s _).symm.trans hm
  have hlen : (s.take m.list.length).length = m.list.length :=
    (List.length_map h).symm.trans (congrArg List.length e)
  exact ⟨⟨s.take m.list.length⟩, congrArg s.take hlen, congrArg Word.mk e⟩

end KSeq

/-- Applying a function to each symbol of a stream is a continuous map. -/
def kahnMap (h : X → Y) : TopSystem.Hom (kahn X) (kahn Y) where
  pt := KSeq.map h
  Ω :=
    { toFun := fun a : KahnFrame Y => (LowerSet.mk {l | a.Mem ((OrderDual.ofDual l).map h)}
        fun _ _ hlm hl => hl.mono (Word.map_mono h hlm) : LowerSet (Word X)ᵒᵈ)
      map_top' := rfl
      map_inf' := fun _ _ => rfl
      map_sSup' := fun S => le_antisymm
        (KahnFrame.le_iff.2 fun l hl => by
          obtain ⟨a, ha, h⟩ := mem_sSup.1 hl
          exact mem_sSup.2 ⟨_, ⟨a, ha, rfl⟩, h⟩)
        (KahnFrame.le_iff.2 fun l hl => by
          obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := mem_sSup.1 hl
          exact mem_sSup.2 ⟨a, ha, h⟩) }
  sat_iff s a := by
    refine Iff.trans ?_ kahn_sat_iff.symm
    constructor
    · rintro ⟨l, hl, hs⟩
      exact ⟨l.map h, hl, hs.map h⟩
    · rintro ⟨_, hm, hs⟩
      obtain ⟨l, hl, rfl⟩ := (KSeq.hasPrefix_map_iff h).1 hs
      exact ⟨l, hm, hl⟩

theorem mem_kahnMap_Ω (h : X → Y) {a : KahnFrame Y} {l : Word X} :
    KahnFrame.Mem ((kahnMap h).Ω a) l ↔ a.Mem (l.map h) := Iff.rfl

/-- Example 5.2.2. The continuous map that complements all the bits of a stream. -/
def complement : TopSystem.Hom (kahn Bool) (kahn Bool) := kahnMap not

/-- Example 5.2.2: `complement` satisfies its recursive definition. -/
theorem complement_cons (b : Bool) (s : KSeq Bool) :
    complement.pt (KSeq.cons b s) = KSeq.cons (if b = false then true else false)
      (complement.pt s) :=
  (KSeq.map_cons not b s).trans (by cases b <;> rfl)

theorem Word.map_not_map_not (l : Word Bool) : (l.map not).map not = l := by
  cases l
  simp [Word.map, Function.comp_def]

/-- Example 5.2.2: `Ωcomplement (starts l) = starts (complement l)`. -/
theorem complement_Ω_starts (l : Word Bool) :
    complement.Ω (starts l) = starts (l.map not) :=
  le_antisymm
    (KahnFrame.le_iff.2 fun m hm => by
      have hm : l ≤ m.map not := hm
      exact m.map_not_map_not ▸ Word.map_mono not hm)
    (KahnFrame.le_iff.2 fun m hm => by
      have hm : l.map not ≤ m := hm
      exact (l.map_not_map_not ▸ Word.map_mono not hm : l ≤ m.map not))

/-- Example 5.2.2: `Ωcomplement (⋁ starts l) = ⋁ starts (complement l)`. -/
theorem complement_Ω_iSup (L : Set (Word Bool)) :
    complement.Ω (⨆ l ∈ L, starts l : KahnFrame Bool) =
      (⨆ l ∈ L, starts (l.map not) : KahnFrame Bool) := by
  refine (map_iSup₂ complement.Ω _).trans ?_
  exact iSup_congr fun l => iSup_congr fun _ => complement_Ω_starts l

/-- Example 5.2.2: the formula for `Ωcomplement` does not depend on how an open is written as a
join. -/
theorem complement_wellDefined {L M : Set (Word Bool)}
    (h : (⨆ l ∈ L, starts l : KahnFrame Bool) = ⨆ m ∈ M, starts m) :
    (⨆ l ∈ L, starts (l.map not) : KahnFrame Bool) = ⨆ m ∈ M, starts (m.map not) := by
  rw [← complement_Ω_iSup, ← complement_Ω_iSup, h]

/-- Complementing twice gives the original stream. -/
theorem complement_complement : complement ⨾ complement = .id (kahn Bool) := by
  refine TopSystem.Hom.ext (funext fun s => ?_) (FrameHom.ext fun a => ?_)
  · change (KSeq.map not (KSeq.map not s)) = s
    cases s <;> simp [KSeq.map, Function.comp_def]
  · refine le_antisymm (KahnFrame.le_iff.2 fun l hl => ?_) (KahnFrame.le_iff.2 fun l hl => ?_)
    · have hl : KahnFrame.Mem a ((l.map not).map not) := hl
      rwa [l.map_not_map_not] at hl
    · change KahnFrame.Mem a ((l.map not).map not)
      rwa [l.map_not_map_not]

end Complement

end TopologyViaLogic
