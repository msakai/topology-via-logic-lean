module

public import TopologyViaLogic.Chapter5.Kahn
public import TopologyViaLogic.Chapter6.Sublocale

/-!
# Chapter 6, Exercises 3 and 4: regular opens, and a sublocale without points

The regular opens of a frame are the fixpoints of double negation. For the Kahn domain, the
sublocale of regular opens has no points at all, so it is a sublocale of a spatial locale that is
not spatial. The book considers bit streams; we allow any set of at least two symbols. With only
one symbol the statements fail, because then every nonempty open is dense.
-/

@[expose] public section

open Order TopologicalSpace

universe u

namespace TopologyViaLogic

/-- Double negation is a nucleus (Exercise 3). Its fixpoints are the regular opens. -/
def doubleNegNucleus (A : Type u) [Frame A] : Nucleus A where
  toFun a := aᶜᶜ
  map_inf' := compl_compl_inf_distrib
  idempotent' a := (compl_compl_compl aᶜ).le
  le_apply' _ := le_compl_compl

theorem doubleNegNucleus_restrict_le_iff {A : Type u} [Frame A] {a b : A} :
    (doubleNegNucleus A).restrict a ≤ (doubleNegNucleus A).restrict b ↔ Disjoint a bᶜ := by
  rw [← le_kerNucleus_iff, kerNucleus_restrict]
  exact le_compl_iff_disjoint_right

theorem doubleNegNucleus_restrict_bot_ne_top {A : Type u} [Frame A] [Nontrivial A] :
    (doubleNegNucleus A).restrict ⊥ ≠ (doubleNegNucleus A).restrict ⊤ := fun h =>
  bot_ne_top (α := A) <| by
    have := doubleNegNucleus_restrict_le_iff.1 h.ge
    rwa [compl_bot, disjoint_self, eq_comm] at this

section Regular

variable {A : Type u} [Frame A]

/-- Exercise 3. An open is regular if it is a fixpoint of double negation. -/
def IsRegularOpen (a : A) : Prop := aᶜᶜ = a

theorem isRegularOpen_iff_mem_range {a : A} :
    IsRegularOpen a ↔ a ∈ Set.range (doubleNegNucleus A) :=
  (Nucleus.mem_range (n := doubleNegNucleus A)).symm

/-- Exercise 4 of Chapter 3: double negation in a topological space. -/
theorem coe_compl_compl_opens {X : Type u} [TopologicalSpace X] (U : Opens X) :
    ((Uᶜᶜ : Opens X) : Set X) = interior (closure (U : Set X)) := by
  rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl, ← closure_compl,
    compl_compl]

/-- Exercise 3. In a topological space, an open set is regular iff it is the interior of its
closure. -/
theorem isRegularOpen_opens_iff {X : Type u} [TopologicalSpace X] {U : Opens X} :
    IsRegularOpen U ↔ (U : Set X) = interior (closure (U : Set X)) := by
  rw [IsRegularOpen, ← SetLike.coe_set_eq, coe_compl_compl_opens, eq_comm]

end Regular

section Kahn

open KahnFrame

variable {X : Type u}

theorem KahnFrame.mem_compl {a : KahnFrame X} {l : Word X} :
    aᶜ.Mem l ↔ ∀ m, l ≤ m → ¬ a.Mem m := by
  rw [← starts_le_iff, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  exact ⟨fun h m hm ha => h (show OrderDual.toDual m ∈ _ from ⟨hm, ha⟩),
    fun h => KahnFrame.le_iff.2 fun m hm => (h m hm.1 hm.2).elim⟩

theorem Word.le_append (l : Word X) (b : X) : l ≤ ⟨l.list ++ [b]⟩ := List.prefix_append _ _

/-- Exercise 4. Every open `starts l` is regular. -/
theorem isRegularOpen_starts [Nontrivial X] (l : Word X) : IsRegularOpen (starts l) := by
  refine le_antisymm (KahnFrame.le_iff.2 fun m hm => ?_) le_compl_compl
  rw [KahnFrame.mem_compl] at hm
  by_contra hlm
  -- It suffices to extend `m` to a list that is not compatible with `l`.
  suffices ∃ m', m ≤ m' ∧ ¬ l ≤ m' ∧ ¬ m' ≤ l by
    obtain ⟨m', h, h1, h2⟩ := this
    refine hm m' h (KahnFrame.mem_compl.2 fun k hk hlk => ?_)
    exact (List.prefix_or_prefix_of_prefix hlk hk).elim h1 h2
  by_cases hml : m ≤ l
  · obtain ⟨r, hr⟩ := hml
    cases r with
    | nil =>
      rw [List.append_nil] at hr
      exact (hlm (hr ▸ List.prefix_rfl : l.list <+: m.list)).elim
    | cons c r =>
      obtain ⟨b, hb⟩ := exists_ne c
      have hc : (⟨m.list ++ [c]⟩ : Word X) ≤ l := ⟨r, by rw [← hr]; simp⟩
      have key {k : Word X} (h1 : (⟨m.list ++ [c]⟩ : Word X) ≤ k)
          (h2 : (⟨m.list ++ [b]⟩ : Word X) ≤ k) : False := by
        have := List.prefix_of_prefix_length_le h2 h1 (by simp)
        have := this.eq_of_length (by simp)
        exact hb (by simpa using this)
      exact ⟨_, m.le_append b, fun h => key (hc.trans h) le_rfl, fun h => key hc h⟩
  · exact ⟨m, le_rfl, hlm, hml⟩

/-- Exercise 4. The complement of `↓s`, as an open. -/
def notBelow (s : KSeq X) : KahnFrame X :=
  (LowerSet.mk {l | ¬ s.HasPrefix (OrderDual.ofDual l)} fun _ _ h hl hm => hl (hm.mono h) :
    LowerSet (Word X)ᵒᵈ)

theorem mem_notBelow {s : KSeq X} {l : Word X} : (notBelow s).Mem l ↔ ¬ s.HasPrefix l := Iff.rfl

theorem kahn_sat_notBelow {s t : KSeq X} : (kahn X).sat t (notBelow s) ↔ ¬ t ≤ s := by
  rw [KSeq.le_iff]
  push Not
  exact kahn_sat_iff.trans (exists_congr fun l => and_comm)

/-- Exercise 4. The set `↓s` is closed. -/
theorem isClosed_Iic_kahn (s : KSeq X) : IsClosed (X := (kahn X).pt) {t : KSeq X | t ≤ s} :=
  ⟨notBelow s, Set.ext fun _ => kahn_sat_notBelow⟩

/-- Exercise 4. The interior of `↓s` is empty. -/
theorem compl_notBelow [Nontrivial X] (s : KSeq X) : (notBelow s)ᶜ = ⊥ := by
  refine le_bot_iff.1 (KahnFrame.le_iff.2 fun l hl => ?_)
  rw [KahnFrame.mem_compl] at hl
  obtain ⟨b, c, hbc⟩ := exists_pair_ne X
  have h (b : X) : s.HasPrefix ⟨l.list ++ [b]⟩ := not_not.1 (hl _ (l.le_append b))
  have := ((h b).le_of_length_le (h c) (by simp)).eq_of_length (by simp)
  exact (hbc (by simpa using this)).elim

theorem compl_compl_notBelow [Nontrivial X] (s : KSeq X) : (notBelow s)ᶜᶜ = ⊤ := by
  rw [compl_notBelow, compl_bot]

/-- Exercise 4. No point of the Kahn domain lies in the sublocale of regular opens: it satisfies
`¬¬U` but not `U`, where `U` is the complement of `↓s`. -/
theorem sat_compl_compl_notBelow [Nontrivial X] (s : KSeq X) :
    (kahn X).sat s ((notBelow s)ᶜᶜ : KahnFrame X) ∧ ¬ (kahn X).sat s (notBelow s) := by
  refine ⟨?_, fun h => kahn_sat_notBelow.1 h le_rfl⟩
  rw [compl_compl_notBelow]
  exact TopSystem.sat_top

/-- Exercise 4. The locale of regular opens of the Kahn domain has no points. -/
theorem isEmpty_points_regular_kahn [Nontrivial X] :
    IsEmpty (FrameHom (Set.range (doubleNegNucleus (KahnFrame X))) Prop) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs⟩ := (TopSystem.isLocalic_iff_bijective.1 isLocalic_kahn).2
    (x.comp (doubleNegNucleus (KahnFrame X)).restrict)
  have hs (a : KahnFrame X) : (kahn X).sat s a ↔ x ((doubleNegNucleus _).restrict a) :=
    Iff.of_eq (DFunLike.congr_fun hs a)
  have h : (doubleNegNucleus (KahnFrame X)).restrict (notBelow s)ᶜᶜ =
      (doubleNegNucleus _).restrict (notBelow s) :=
    Subtype.ext ((doubleNegNucleus (KahnFrame X)).idempotent (notBelow s))
  have := sat_compl_compl_notBelow s
  exact this.2 ((hs _).2 (h ▸ (hs _).1 this.1))

instance [Nonempty X] : Nontrivial (KahnFrame X) :=
  ⟨⊥, ⊤, fun h => by
    obtain ⟨_, ⟨⟩, _⟩ := KahnFrame.mem_sSup.1
      ((sSup_empty (α := KahnFrame X)).symm ▸ h ▸ KahnFrame.mem_top ⟨[]⟩)⟩

/-- Exercise 4. The regular opens of the Kahn domain form a sublocale that is not spatial, although
the Kahn domain itself is. -/
theorem not_isSpatial_regular_kahn [Nontrivial X] :
    ¬ (TopSystem.ofFrame (Set.range (doubleNegNucleus (KahnFrame X)))).IsSpatial := fun h =>
  doubleNegNucleus_restrict_bot_ne_top (A := KahnFrame X) <| by
    refine h.ext fun x => ?_
    exact (isEmpty_points_regular_kahn (X := X)).elim x

end Kahn

end TopologyViaLogic
