module

public import TopologyViaLogic.Chapter5.Examples
public import TopologyViaLogic.Chapter5.KahnPresentation
public import TopologyViaLogic.Chapter6.GeneralProduct
public import TopologyViaLogic.Chapter6.Subsystem

/-!
# Chapter 6, Exercise 11: Cantor space

The frame `Ω2^ω` of Definition 3.7.6 is `TotalBits`, presented by the observations `sₙ = b` with
the laws that every bit is 0 or 1 but not both. We show that its locale is spatial, that its points
are the infinite bit streams, that it is a sublocale of the Kahn domain, and that it is the product
of countably many copies of the discrete space with two points. As a space it is the usual product
space `ℕ → Bool`.
-/

@[expose] public section

open Order TopologicalSpace

namespace TopologyViaLogic

open KahnFrame

namespace TotalBits

theorem isCompl_bit (n : ℕ) (b : Bool) : IsCompl (bit n b) (bit n !b) := by
  obtain ⟨h1, h2⟩ := validates_totalRel_iff.1 (Fr.validates_of (R := TotalRel))
  have h : IsCompl (bit n false) (bit n true) :=
    isCompl_iff.2 ⟨disjoint_iff.2 (h1 n), codisjoint_iff.2 (h2 n)⟩
  cases b
  exacts [h, h.symm]

theorem iSup_bit (n : ℕ) : ⨆ b, bit n b = ⊤ := by
  rw [iSup_bool_eq]
  exact (isCompl_bit n true).sup_eq_top

/-- A homomorphism is onto `Ω2^ω` if its range contains the observations `sₙ = b`. -/
theorem surjective_of_bit {A : Type*} [Frame A] (f : FrameHom A TotalBits)
    (h : ∀ n b, ∃ a, f a = bit n b) : Function.Surjective f := by
  intro x
  choose g hg using h
  obtain ⟨y, rfl⟩ := (isPresentedBy_of TotalRel).exists_lift_eq x
  refine ⟨FreeFrame.lift (fun p : ℕ × Bool => g p.1 p.2) y, ?_⟩
  rw [← FreeFrame.lift_comp]
  exact congrArg (FreeFrame.lift · y) (funext fun p => hg p.1 p.2)

theorem validates_kahnRel : Validates (KahnRel Bool) (Fr.of TotalRel) :=
  validates_kahnRel_bool_iff.2 ⟨fun n => (isCompl_bit n false).inf_eq_bot, fun n =>
    le_top.trans_eq (isCompl_bit n false).sup_eq_top.symm⟩

end TotalBits

open TotalBits

/-- Exercise 11. The homomorphism from the frame of the Kahn domain onto `Ω2^ω`. -/
def kahnToBits : FrameHom (KahnFrame Bool) TotalBits := kahnLift _ validates_kahnRel

theorem kahnToBits_symbol (n : ℕ) (b : Bool) : kahnToBits (symbol (n, b)) = bit n b :=
  kahnLift_symbol _ (n, b)

theorem kahnToBits_starts (l : Word Bool) :
    kahnToBits (starts l) = startsOf (Fr.of TotalRel) l := by
  rw [← startsOf_symbol, map_startsOf]
  exact congrArg (startsOf · l) (funext fun g => kahnToBits_symbol g.1 g.2)

theorem kahnToBits_surjective : Function.Surjective kahnToBits :=
  surjective_of_bit _ fun n b => ⟨_, kahnToBits_symbol n b⟩

/-- In `Ω2^ω`, every finite list of bits is continued. -/
theorem startsOf_le_iSup_append (l : Word Bool) :
    kahnToBits (starts l) ≤ ⨆ b, kahnToBits (starts ⟨l.list ++ [b]⟩) := by
  simp only [kahnToBits_starts]
  rw [← inf_top_eq (startsOf _ l), ← iSup_bit l.list.length, inf_iSup_eq]
  refine iSup_mono fun b => le_startsOf_iff.2 fun n c hc => ?_
  have hc : (l.list ++ [b])[n]? = some c := hc
  rcases lt_trichotomy n l.list.length with hn | rfl | hn
  · rw [List.getElem?_append_left hn] at hc
    exact inf_le_left.trans (startsOf_le hc)
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hc
    obtain rfl : b = c := Option.some.inj hc
    exact inf_le_right
  · have := (List.getElem?_eq_some_iff.1 hc).1
    rw [List.length_append, List.length_singleton] at this
    omega

/-- The key step for spatiality: if `starts l ≤ a` fails in `Ω2^ω`, then some infinite stream
that continues `l` does not satisfy `a`. -/
theorem exists_inf_of_not_le {a : KahnFrame Bool} {l : Word Bool}
    (h : ¬ kahnToBits (starts l) ≤ kahnToBits a) :
    ∃ f : ℕ → Bool, (KSeq.inf f).HasPrefix l ∧ ¬ (kahn Bool).sat (.inf f) a := by
  have step (m : {m : Word Bool // ¬ kahnToBits (starts m) ≤ kahnToBits a}) :
      ∃ b, ¬ kahnToBits (starts ⟨m.1.list ++ [b]⟩) ≤ kahnToBits a := by
    by_contra! H
    exact m.2 ((startsOf_le_iSup_append m.1).trans (iSup_le H))
  choose next hnext using step
  let L (n : ℕ) : {m : Word Bool // ¬ kahnToBits (starts m) ≤ kahnToBits a} :=
    n.rec ⟨l, h⟩ fun _ m => ⟨⟨m.1.list ++ [next m]⟩, hnext m⟩
  have hL : Monotone fun n => (L n).1 :=
    monotone_nat_of_le_succ fun n => List.prefix_append (L n).1.list [next (L n)]
  have hlen (n : ℕ) : n ≤ (L n).1.list.length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      change n + 1 ≤ ((L n).1.list ++ [next (L n)]).length
      rw [List.length_append]
      exact Nat.succ_le_succ ih
  let f (n : ℕ) : Bool := (L (n + 1)).1.list[n]'(hlen (n + 1))
  have hf (k : ℕ) : (KSeq.inf f).HasPrefix (L k).1 := by
    refine List.ext_getElem (by simp [KSeq.take]) fun i hi hi' => ?_
    simp only [KSeq.take, List.getElem_map, List.getElem_range]
    have h1 := List.IsPrefix.getElem (hL (le_max_left (i + 1) k)) (hlen (i + 1))
    have h2 := List.IsPrefix.getElem (hL (le_max_right (i + 1) k)) hi'
    exact h1.trans h2.symm
  refine ⟨f, hf 0, ?_⟩
  rintro ⟨m, hm, hfm⟩
  have hle : m ≤ (L m.list.length).1 := hfm.le_of_length_le (hf _) (hlen _)
  exact (L m.list.length).2 (OrderHomClass.mono kahnToBits (starts_le_iff.2 (hm.mono hle)))

theorem kahn_inf_sat_symbol {X : Type*} {f : ℕ → X} {n : ℕ} {b : X} :
    (kahn X).sat (.inf f) (symbol (n, b)) ↔ f n = b := by
  rw [kahn_sat_symbol, show (KSeq.inf f).take (n + 1) = (List.range (n + 1)).map f from rfl,
    List.getElem?_map, List.getElem?_range (Nat.lt_succ_self n)]
  exact Option.some_inj

theorem validates_stream (f : ℕ → Bool) : Validates TotalRel fun g => f g.1 = g.2 :=
  validates_totalRel_iff.2 ⟨fun n => by simp, fun n => by simp⟩

/-- Exercise 11. The locale `2^ω`, with the infinite bit streams as points; see
`isLocalic_cantor`. -/
def cantor : TopSystem.{0, 0} where
  pt := ℕ → Bool
  Ω := TotalBits
  sat f := Fr.lift (fun g => f g.1 = g.2) (validates_stream f)

theorem cantor_sat_bit {f : ℕ → Bool} {n : ℕ} {b : Bool} :
    cantor.sat f (bit n b) ↔ f n = b := Iff.of_eq (Fr.lift_of _ (validates_stream f) (n, b))

/-- Exercise 11. The inclusion of `2^ω` in the Kahn domain. -/
def cantorIncl : TopSystem.Hom cantor (kahn Bool) where
  pt := KSeq.inf
  Ω := kahnToBits
  sat_iff f a := by
    have hv : Validates (KahnRel Bool) fun g => (kahn Bool).sat (.inf f) (symbol g) := by
      intro x y hxy
      have e (z) : FreeFrame.lift (fun g => (kahn Bool).sat (.inf f) (symbol g)) z =
        (kahn Bool).sat (.inf f) (FreeFrame.lift symbol z) := FreeFrame.lift_comp _ _ z
      rw [e, e]
      exact OrderHomClass.mono ((kahn Bool).sat (.inf f)) (validates_symbol x y hxy)
    obtain ⟨k, -, hk⟩ := isPresentedBy_kahnRel.existsUnique_lift _ hv
    have h1 : (cantor.sat f).comp kahnToBits = k := hk _ fun g => by
      refine (congrArg (cantor.sat f) (kahnToBits_symbol g.1 g.2)).trans (propext ?_)
      exact cantor_sat_bit.trans kahn_inf_sat_symbol.symm
    have h2 : (kahn Bool).sat (.inf f) = k := hk _ fun _ => rfl
    exact Iff.of_eq (DFunLike.congr_fun (h1.trans h2.symm) a)

/-- Exercise 11. `2^ω` is a sublocale of the Kahn domain. -/
theorem isEmbedding_cantorIncl : cantorIncl.IsEmbedding :=
  ⟨fun _ _ h => KSeq.inf.inj h, kahnToBits_surjective⟩

/-- Exercise 11. The locale `2^ω` is spatial. -/
theorem isSpatial_cantor : cantor.IsSpatial := by
  refine ((TopSystem.isSpatial_tfae _).out 1 3 :).2 fun (x y : TotalBits) h => ?_
  obtain ⟨a, rfl⟩ := kahnToBits_surjective x
  obtain ⟨b, rfl⟩ := kahnToBits_surjective y
  rw [eq_iSup_starts a, map_iSup]
  refine iSup_le fun l => ?_
  by_contra hl
  obtain ⟨f, hf, hfb⟩ := exists_inf_of_not_le hl
  exact hfb ((cantorIncl.sat_iff f b).1 (h f ((cantorIncl.sat_iff f a).2 ⟨l.1, l.2, hf⟩)))

/-- Exercise 11. The points of the locale of `Ω2^ω` are the infinite bit streams. -/
theorem isLocalic_cantor : cantor.IsLocalic := by
  rw [TopSystem.isLocalic_iff_bijective]
  constructor
  · intro (f : ℕ → Bool) (g : ℕ → Bool) h
    exact funext fun n => (cantor_sat_bit.1 ((Iff.of_eq (DFunLike.congr_fun h (bit n (f n)))).1
      (cantor_sat_bit.2 rfl))).symm
  · intro (x : FrameHom TotalBits Prop)
    have hx (n : ℕ) : ∃ b, x (bit n b) := by
      have h : x (⨆ b, bit n b) := by rw [iSup_bit, map_top]; trivial
      rwa [map_iSup, iSup_Prop_eq] at h
    choose f hf using hx
    refine ⟨f, Fr.hom_ext fun ⟨n, b⟩ => propext (cantor_sat_bit.trans ⟨?_, fun h => ?_⟩)⟩
    · rintro rfl
      exact hf n
    · by_contra hb
      have hb : (!f n) = b := by
        revert hb
        cases f n <;> cases b <;> simp
      have : x (bit n (f n) ⊓ bit n !f n) := by
        rw [map_inf]
        exact ⟨hf n, hb ▸ h⟩
      rw [(isCompl_bit n _).inf_eq_bot, map_bot] at this
      exact this

section Product

/-- The discrete space with two points. -/
abbrev two : TopSystem.{0, 0} := TopSystem.ofSpace Bool

/-- The `n`th projection from `2^ω` on opens. -/
def bitHom (n : ℕ) : FrameHom (Opens Bool) TotalBits where
  toFun U := ⨆ b : {b // b ∈ U}, bit n b.1
  map_top' := by
    rw [← iSup_bit n]
    exact le_antisymm (iSup_le fun b => le_iSup (bit n) b.1)
      (iSup_le fun b => le_iSup_of_le ⟨b, trivial⟩ le_rfl)
  map_inf' U V := by
    refine le_antisymm (iSup_le fun b => le_inf (le_iSup_of_le ⟨b.1, b.2.1⟩ le_rfl)
      (le_iSup_of_le ⟨b.1, b.2.2⟩ le_rfl)) ?_
    rw [iSup_inf_iSup]
    refine iSup_le fun ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ => ?_
    by_cases h : c = b
    · subst h
      exact inf_le_left.trans (le_iSup_of_le ⟨c, hb, hc⟩ le_rfl)
    · have h : c = !b := by
        revert h
        cases b <;> cases c <;> simp
      subst h
      exact (isCompl_bit n b).inf_eq_bot.trans_le bot_le
  map_sSup' S := by
    refine le_antisymm (iSup_le fun ⟨b, hb⟩ => ?_) (sSup_le ?_)
    · obtain ⟨U, hU, hbU⟩ := Opens.mem_sSup.1 hb
      exact le_sSup_of_le ⟨U, hU, rfl⟩ (le_iSup_of_le ⟨b, hbU⟩ le_rfl)
    · rintro _ ⟨U, hU, rfl⟩
      exact iSup_le fun b => le_iSup_of_le ⟨b.1, Opens.mem_sSup.2 ⟨U, hU, b.2⟩⟩ le_rfl

/-- The `n`th projection from `2^ω`. -/
def bitProj (n : ℕ) : TopSystem.Hom cantor two where
  pt f := f n
  Ω := bitHom n
  sat_iff f U := by
    refine (Iff.of_eq (map_iSup (cantor.sat f) _)).trans ?_
    rw [iSup_Prop_eq]
    exact ⟨fun ⟨b, hb⟩ => cantor_sat_bit.1 hb ▸ b.2, fun h => ⟨⟨f n, h⟩, cantor_sat_bit.2 rfl⟩⟩

/-- The open set with one element of a discrete space. -/
def singletonOpen (b : Bool) : Opens Bool := ⟨{b}, isOpen_discrete _⟩

theorem bitHom_singletonOpen (n : ℕ) (b : Bool) : bitHom n (singletonOpen b) = bit n b :=
  le_antisymm (iSup_le fun c => (congrArg (bit n) c.2).le) (le_iSup_of_le ⟨b, rfl⟩ le_rfl)

theorem iSup_singletonOpen (U : Opens Bool) : ⨆ b : {b // b ∈ U}, singletonOpen b.1 = U :=
  le_antisymm (iSup_le fun b => by rintro _ rfl; exact b.2) fun b hb =>
    Opens.mem_iSup.2 ⟨⟨b, hb⟩, rfl⟩

theorem validates_singletonOpen : Validates TotalRel fun g : ℕ × Bool =>
    iTensorIn (fun _ : ℕ => Opens Bool) g.1 (singletonOpen g.2) := by
  refine validates_totalRel_iff.2 ⟨fun n => ?_, fun n => ?_⟩
  · rw [← map_inf, ← map_bot (iTensorIn (fun _ : ℕ => Opens Bool) n)]
    refine congrArg _ (Opens.ext (Set.ext fun b => ?_))
    exact iff_of_false (fun h => Bool.false_ne_true (h.1.symm.trans h.2)) fun h => h
  · rw [← map_sup, ← map_top (iTensorIn (fun _ : ℕ => Opens Bool) n)]
    refine congrArg _ (Opens.ext (Set.ext fun b => iff_of_true ?_ trivial))
    cases b
    · exact .inl rfl
    · exact .inr rfl

/-- The homomorphism inverse to the one of `cantorHomeoPi`. -/
def bitsToTensor : FrameHom TotalBits (ITensor fun _ : ℕ => Opens Bool) :=
  Fr.lift _ validates_singletonOpen

theorem bitsToTensor_bit (n : ℕ) (b : Bool) :
    bitsToTensor (bit n b) = iTensorIn (fun _ : ℕ => Opens Bool) n (singletonOpen b) :=
  Fr.lift_of _ validates_singletonOpen (n, b)

theorem bitsToTensor_bitHom (n : ℕ) (U : Opens Bool) :
    bitsToTensor (bitHom n U) = iTensorIn (fun _ : ℕ => Opens Bool) n U := by
  conv_rhs => rw [← iSup_singletonOpen U, map_iSup]
  exact (map_iSup bitsToTensor _).trans (iSup_congr fun b => bitsToTensor_bit n b.1)

/-- Exercise 11. `2^ω` is the product of countably many copies of the discrete space `2`. -/
noncomputable def cantorHomeoPi : TopSystem.Homeo cantor (TopSystem.pi fun _ : ℕ => two) :=
  .ofBijective (TopSystem.piLift bitProj) Function.bijective_id <| by
    have h (n : ℕ) (U : Opens Bool) :
        iTensorLift bitHom (iTensorIn (fun _ : ℕ => Opens Bool) n U) = bitHom n U :=
      DFunLike.congr_fun (iTensorLift_comp_in bitHom n) U
    have h' : bitsToTensor.comp (iTensorLift bitHom) = .id _ :=
      iTensor_hom_ext fun n => FrameHom.ext fun (U : Opens Bool) =>
        (congrArg bitsToTensor (h n U)).trans (bitsToTensor_bitHom n U)
    exact ⟨Function.LeftInverse.injective (g := bitsToTensor) (DFunLike.congr_fun h'),
      surjective_of_bit _ fun n b =>
        ⟨_, (h n (singletonOpen b)).trans (bitHom_singletonOpen n b)⟩⟩

/-- The set of infinite streams with a given initial segment is open in the product topology. -/
theorem isOpen_hasPrefix (l : Word Bool) :
    IsOpen {f : ℕ → Bool | (KSeq.inf f).HasPrefix l} := by
  have : {f : ℕ → Bool | (KSeq.inf f).HasPrefix l} =
      ⋂ i : Fin l.list.length, (fun f => f i) ⁻¹' {l.list[i]} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h i
      have h : (List.range l.list.length).map f = l.list := h
      simpa using List.getElem_of_eq h (i := i.1) (by simp)
    · intro h
      exact List.ext_getElem (by simp [KSeq.take]) fun i hi hi' => by
        simpa [KSeq.take] using h ⟨i, hi'⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply _)

/-- The topology on the points of `2^ω` is the product topology. -/
theorem topology_cantor :
    TopSystem.instTopologicalSpacePt cantor =
      (Pi.topologicalSpace : TopologicalSpace (ℕ → Bool)) := by
  refine le_antisymm (le_iInf fun n => ?_) ?_
  · rintro _ ⟨V, hV, rfl⟩
    exact ⟨bitHom n ⟨V, hV⟩, Set.ext fun f => (bitProj n).sat_iff f (⟨V, hV⟩ : Opens Bool)⟩
  · rintro _ ⟨(c : TotalBits), rfl⟩
    obtain ⟨a, rfl⟩ := kahnToBits_surjective c
    have : cantor.extent (kahnToBits a) =
        ⋃ l : {l // a.Mem l}, {f : ℕ → Bool | (KSeq.inf f).HasPrefix l.1} := Set.ext fun f => by
      refine (cantorIncl.sat_iff f a).trans (Iff.trans ?_ Set.mem_iUnion.symm)
      exact ⟨fun ⟨l, hl, h⟩ => ⟨⟨l, hl⟩, h⟩, fun ⟨l, h⟩ => ⟨l.1, l.2, h⟩⟩
    have h : @IsOpen (ℕ → Bool) Pi.topologicalSpace
        (⋃ l : {l // a.Mem l}, {f : ℕ → Bool | (KSeq.inf f).HasPrefix l.1}) :=
      @isOpen_iUnion _ _ Pi.topologicalSpace _ fun l => isOpen_hasPrefix l.1
    exact this ▸ h

/-- Exercise 11. As a space, `2^ω` is the usual Cantor space `ℕ → Bool`. -/
noncomputable def cantorHomeo : TopSystem.Homeo cantor (TopSystem.ofSpace (ℕ → Bool)) :=
  isSpatial_cantor.homeoSpat.trans (TopSystem.homeoOfTopologyEq topology_cantor)

end Product

end TopologyViaLogic
