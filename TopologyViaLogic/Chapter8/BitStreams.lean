module

public import Mathlib.Data.Set.Finite.List
public import TopologyViaLogic.Chapter5.Kahn
public import TopologyViaLogic.Chapter8.HofmannMislove

/-!
# Section 8.4: examples with bit streams

The results hold for the Kahn domain on any set `X` of symbols; for Proposition 8.4.2, `X` must
be finite, as the book remarks.
-/

@[expose] public section

universe u

namespace TopologyViaLogic

open TopSystem KahnFrame

variable {X : Type u}

/-- The finite points of the Kahn domain given by a set of words. -/
def finPoints (S : Set (Word X)) : Set (KSeq X) := (fun l : Word X => KSeq.fin l.list) '' S

theorem mem_saturation_finPoints {S : Set (Word X)} {s : KSeq X} :
    s ∈ (kahn X).saturation (finPoints S) ↔ ∃ l ∈ S, s.HasPrefix l := by
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, KSeq.fin_le_iff.1 (spec_kahn_iff.1 h)⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, ⟨l, hl, rfl⟩, spec_kahn_iff.2 (KSeq.fin_le_iff.2 h)⟩

theorem TopSystem.saturation_saturation {D : TopSystem} (C : Set D.pt) :
    D.saturation (D.saturation C) = D.saturation C := by
  rw [saturation_eq_pointsOf C, saturation_pointsOf]

/-- The upper closure of a finite set of points is compact. -/
theorem TopSystem.isCompactSet_saturation {D : TopSystem} {C : Set D.pt}
    (h : D.IsCompactSet C) : D.IsCompactSet (D.saturation C) := by
  rw [IsCompactSet, conj_saturation]; exact h

theorem isCompactSet_saturation_finPoints {S : Set (Word X)} (hS : S.Finite) :
    (kahn X).IsCompactSet ((kahn X).saturation (finPoints S)) :=
  TopSystem.isCompactSet_saturation (isCompactSet_of_finite (hS.image _))

/-- The observation `starts l` is compact as well as open. -/
theorem isCompactSet_extent_starts (l : Word X) :
    (kahn X).IsCompactSet ((kahn X).extent (starts l)) := by
  have : (kahn X).extent (starts l) = (kahn X).saturation (finPoints {l}) := by
    ext s
    refine kahn_sat_starts.trans (Iff.trans ?_ mem_saturation_finPoints.symm)
    simp
  rw [this]
  exact isCompactSet_saturation_finPoints (Set.finite_singleton l)

/-- Proposition 8.4.1. The compact open sets of the Kahn domain are the upper closures of finite
sets of finite points. -/
theorem isCompactSet_and_isOpen_kahn_iff {U : Set (kahn X).pt} :
    (kahn X).IsCompactSet U ∧ IsOpen U ↔
      ∃ S : Set (Word X), S.Finite ∧ U = (kahn X).saturation (finPoints S) := by
  constructor
  · rintro ⟨hU, a, rfl⟩
    have ha : a = sSup (starts '' {l | a.Mem l}) := by
      conv_lhs => rw [eq_iSup_starts a]
      rw [sSup_image, iSup_subtype]
      rfl
    obtain ⟨T, hT, hcov⟩ := isCompactSet_iff_finite.1 hU (starts '' {l | a.Mem l})
      (subset_of_eq (congrArg (kahn X).extent ha))
    classical
    obtain ⟨S, hS, rfl⟩ := Finset.subset_set_image_iff.1 hT
    refine ⟨S, S.finite_toSet, subset_antisymm (fun s hs => ?_) fun s hs => ?_⟩
    · have := hcov hs
      rw [mem_extent, Finset.sup_id_eq_sSup, sat_sSup] at this
      obtain ⟨b, hb, hsb⟩ := this
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      exact mem_saturation_finPoints.2 ⟨l, hl, kahn_sat_starts.1 hsb⟩
    · obtain ⟨l, hl, hsl⟩ := mem_saturation_finPoints.1 hs
      exact ⟨l, hS hl, hsl⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨isCompactSet_saturation_finPoints hS, ⨆ l ∈ S, starts l, Set.ext fun s => ?_⟩
    refine Iff.trans ?_ mem_saturation_finPoints.symm
    refine (Iff.of_eq (congrArg ((kahn X).sat s) sSup_image.symm)).trans
      ((sat_sSup (D := kahn X) (x := s) _).trans ?_)
    exact Set.exists_mem_image.trans
      (exists_congr fun l => and_congr_right fun _ => kahn_sat_starts)

variable (X) in
/-- The set of infinite sequences. -/
def infSeqs : Set (KSeq X) := Set.range KSeq.inf

/-- The compact open `Uₙ` of the proof of Proposition 8.4.2. -/
def longSeqs (X : Type u) (n : ℕ) : Set (KSeq X) :=
  (kahn X).saturation (finPoints {l : Word X | l.list.length = n})

theorem mem_longSeqs {n : ℕ} {s : KSeq X} : s ∈ longSeqs X n ↔ (s.take n).length = n := by
  refine mem_saturation_finPoints.trans ⟨?_, fun h => ⟨⟨s.take n⟩, h, ?_⟩⟩
  · rintro ⟨l, rfl, hl⟩
    exact congrArg List.length hl
  · change s.take (s.take n).length = s.take n
    rw [h]

theorem iInter_longSeqs : ⋂ n, longSeqs X n = infSeqs X := by
  ext s
  simp only [Set.mem_iInter, mem_longSeqs]
  constructor
  · intro h
    cases s with
    | fin l =>
      have := h (l.length + 1)
      simp [KSeq.take] at this
    | inf f => exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩ n
    simp [KSeq.take]

theorem longSeqs_anti : Antitone (longSeqs X) := by
  intro m n h s hs
  rw [mem_longSeqs] at hs ⊢
  rw [← s.take_take h, List.length_take, hs]
  exact min_eq_left h

/-- Proposition 8.4.2. For a finite alphabet, the set of infinite sequences is compact. -/
theorem isCompactSet_infSeqs [Finite X] : (kahn X).IsCompactSet (infSeqs X) := by
  rw [← iInter_longSeqs, ← Set.sInter_range]
  refine (isLocalic_kahn.conj_sInter (Set.range_nonempty _) ?_ ?_).2
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩, longSeqs_anti (le_max_left m n), longSeqs_anti (le_max_right m n)⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨isCompactSet_saturation_finPoints ?_, saturation_saturation _⟩
    · refine (List.finite_length_eq X n).preimage (f := Word.list) ?_
      rintro ⟨l⟩ - ⟨m⟩ - h
      exact congrArg Word.mk h

end TopologyViaLogic
