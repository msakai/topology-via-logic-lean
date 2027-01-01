module

public import TopologyViaLogic.Chapter11.Lists

/-!
# Section 11.5, second part: the domain of lists

We construct a solution of the domain equation `D ≅ ({nil} + A × D)⊥` for every locally compact
spatial `A`, in particular for spectral algebraic `A`. Its points are, as described in the book, the
terminated finite lists, the unterminated finite lists and the infinite lists. The book obtains it
as a bilimit; that this gives the same result is shown in `TopologyViaLogic.Chapter11.ListBilimit`.
-/

@[expose] public section

open Order TopologicalSpace Topology

universe u v

namespace TopologyViaLogic

/-- Lists over `X`, terminated or not. The value at `n` is `some (some x)` if `x` is the `n`-th
element, `some none` if the list is known to end there, and `none` if nothing is known. -/
def ListPt (X : Type u) : Type u :=
  {s : ℕ → Option (Option X) // ∀ n, (∀ x, s n ≠ some (some x)) → s (n + 1) = none}

namespace ListPt

variable {X : Type u}

/-- The unterminated empty list. -/
def bot : ListPt X := ⟨fun _ => none, fun _ _ => rfl⟩

/-- The terminated empty list. -/
def nil : ListPt X := ⟨fun n => Nat.casesOn n (some none) fun _ => none, fun _ _ => rfl⟩

/-- The list `x :: l`. -/
def cons (x : X) (l : ListPt X) : ListPt X :=
  ⟨fun n => Nat.casesOn n (some (some x)) l.1, fun n h => by
    cases n with
    | zero => exact (h x rfl).elim
    | succ n => exact l.2 n h⟩

/-- The list without its first element. -/
def tail (l : ListPt X) : ListPt X := ⟨fun n => l.1 (n + 1), fun n h => l.2 (n + 1) h⟩

theorem tail_cons (x : X) (l : ListPt X) : (cons x l).tail = l := rfl

theorem eq_none_of_zero {l : ListPt X} (h : ∀ x, l.1 0 ≠ some (some x)) (n : ℕ) :
    l.1 (n + 1) = none := by
  induction n with
  | zero => exact l.2 0 h
  | succ n ih => exact l.2 (n + 1) fun x hx => by simp [ih] at hx

/-- `unfold`. -/
def uncons (l : ListPt X) : Option (PUnit.{1} ⊕ X × ListPt X) :=
  match l.1 0 with
  | none => none
  | some none => some (.inl ⟨⟩)
  | some (some x) => some (.inr (x, l.tail))

/-- `fold`. -/
def ofOption : Option (PUnit.{1} ⊕ X × ListPt X) → ListPt X
  | none => bot
  | some (.inl _) => nil
  | some (.inr p) => cons p.1 p.2

theorem uncons_ofOption (p : Option (PUnit.{1} ⊕ X × ListPt X)) : uncons (ofOption p) = p := by
  rcases p with _ | ⟨_ | _⟩ <;> rfl

theorem eq_bot_or_nil_or_cons (l : ListPt X) : l = bot ∨ l = nil ∨ ∃ x l', l = cons x l' := by
  rcases h : l.1 0 with _ | _ | x
  · refine .inl (Subtype.ext (funext fun n => ?_))
    cases n with
    | zero => exact h
    | succ n => exact eq_none_of_zero (by simp [h]) n
  · refine .inr (.inl (Subtype.ext (funext fun n => ?_)))
    cases n with
    | zero => exact h
    | succ n => exact eq_none_of_zero (by simp [h]) n
  · refine .inr (.inr ⟨x, l.tail, Subtype.ext (funext fun n => ?_)⟩)
    cases n with
    | zero => exact h
    | succ n => rfl

theorem ofOption_uncons (l : ListPt X) : ofOption (uncons l) = l := by
  rcases l.eq_bot_or_nil_or_cons with rfl | rfl | ⟨x, l, rfl⟩ <;> rfl

end ListPt

namespace TopSystem

variable {A : TopSystem.{u, v}}

/-- The set of lists that are known to end at `n`. -/
def endsAt (A : TopSystem.{u, v}) (n : ℕ) : Set (ListPt A.pt) := {l | l.1 n = some none}

/-- The set of lists whose `n`-th element satisfies `a`. -/
def nthSat (n : ℕ) (a : A.Ω) : Set (ListPt A.pt) := {l | ∃ x, l.1 n = some (some x) ∧ A.sat x a}

/-- The topology on lists: what can be observed is that a list ends at a given place, and the
observable properties of its elements. -/
@[instance_reducible]
def listTopology (A : TopSystem.{u, v}) : TopologicalSpace (ListPt A.pt) :=
  .generateFrom (Set.range (endsAt A) ∪ Set.range fun p : ℕ × A.Ω => nthSat p.1 p.2)

/-- The domain of lists over `A`. -/
def listDomain (A : TopSystem.{u, v}) : TopSystem.{u, u} := @ofSpace (ListPt A.pt) (listTopology A)

theorem isSpatial_listDomain : (listDomain A).IsSpatial :=
  let _ := listTopology A
  isSpatial_ofSpace _

/-- An open set of lists, as an open of the system. -/
def listSetOpen (V : Set (ListPt A.pt)) (hV : IsOpen[listTopology A] V) : (listDomain A).Ω :=
  letI := listTopology A
  (⟨V, hV⟩ : Opens (ListPt A.pt))

theorem sat_listSetOpen {V : Set (ListPt A.pt)} {hV : IsOpen[listTopology A] V} {l : ListPt A.pt} :
    (listDomain A).sat l (listSetOpen V hV) ↔ l ∈ V := Iff.rfl

theorem isOpen_listDomain (U : (listDomain A).Ω) :
    IsOpen[listTopology A] {l | (listDomain A).sat l U} :=
  let _ := listTopology A
  Opens.isOpen (α := ListPt A.pt) U

theorem isOpen_endsAt (n : ℕ) : IsOpen[listTopology A] (endsAt A n) :=
  .basic _ (.inl ⟨n, rfl⟩)

theorem isOpen_nthSat (n : ℕ) (a : A.Ω) : IsOpen[listTopology A] (nthSat n a) :=
  .basic _ (.inr ⟨(n, a), rfl⟩)

theorem isOpen_tail_preimage {V : Set (ListPt A.pt)} (hV : IsOpen[listTopology A] V) :
    IsOpen[listTopology A] (ListPt.tail ⁻¹' V) := by
  let _ := listTopology A
  have : Continuous (ListPt.tail (X := A.pt)) := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ (⟨n, rfl⟩ | ⟨⟨n, a⟩, rfl⟩)
    exacts [isOpen_endsAt (n + 1), isOpen_nthSat (n + 1) a]
  exact hV.preimage this

theorem isOpen_uncons (U : (listFunctor A (listDomain A)).Ω) : IsOpen[listTopology A]
    {l : ListPt A.pt | (listFunctor A (listDomain A)).sat l.uncons U} := by
  let _ := listTopology A
  rcases eq_top_or_liftOpen (D := add onePoint.{0} (prod A (listDomain A))) U with rfl | ⟨W, rfl⟩
  · have : {l : ListPt A.pt | (listFunctor A (listDomain A)).sat l.uncons ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun _ => sat_top (D := listFunctor A (listDomain A))
    exact this ▸ isOpen_univ
  obtain ⟨V, W⟩ := W
  refine isOpen_iff_forall_mem_open.2 fun l hl => ?_
  rcases l.eq_bot_or_nil_or_cons with rfl | rfl | ⟨x, l, rfl⟩
  · exact (sat_none_listOpen (A := A) (D := listDomain A) (U := V) (W := W) hl).elim
  · refine ⟨endsAt A 0, fun l' hl' => ?_, isOpen_endsAt 0, rfl⟩
    rcases l'.eq_bot_or_nil_or_cons with rfl | rfl | ⟨x, l', rfl⟩
    · cases hl'
    · exact hl
    · cases hl'
  · obtain ⟨a, d, had, hx, hld⟩ := prod_sat_iff.1
      (sat_cons_listOpen (A := A) (D := listDomain A) (U := V) (W := W) |>.1 hl)
    refine ⟨nthSat 0 a ∩ ListPt.tail ⁻¹' {l | (listDomain A).sat l d}, ?_,
      (isOpen_nthSat 0 a).inter (isOpen_tail_preimage (isOpen_listDomain d)), ⟨x, rfl, hx⟩, hld⟩
    rintro l' ⟨⟨y, hy, hya⟩, hl'⟩
    rcases l'.eq_bot_or_nil_or_cons with rfl | rfl | ⟨z, l', rfl⟩
    · cases hy
    · cases hy
    · obtain rfl : z = y := Option.some_injective _ (Option.some_injective _ hy)
      exact sat_cons_listOpen (A := A) (D := listDomain A) (U := V) (W := W) |>.2
        (prod_sat_iff.2 ⟨a, d, had, hya, hl'⟩)

theorem exists_fold_open_list {V : Set (ListPt A.pt)} (hV : IsOpen[listTopology A] V) :
    ∃ U : (listFunctor A (listDomain A)).Ω, ∀ p,
      (listFunctor A (listDomain A)).sat p U ↔ ListPt.ofOption p ∈ V := by
  induction hV with
  | basic V hV =>
    have hcons (a : A.Ω) (d : (listDomain A).Ω) (x : A.pt) (l : ListPt A.pt) :
        (listFunctor A (listDomain A)).sat (some (.inr (x, l))) (listOpen ⊥ (tmul a d)) ↔
          A.sat x a ∧ (listDomain A).sat l d :=
      sat_cons_listOpen.trans (prod_sat_tmul (D := A) (E := listDomain A) x l a d)
    have hnil (W : Tensor A.Ω (listDomain A).Ω) (x : PUnit) :
        ¬ (listFunctor A (listDomain A)).sat (some (.inl x)) (listOpen ⊥ W) := fun h =>
      not_sat_bot ((sat_nil_listOpen (A := A) (D := listDomain A)).1 h)
    rcases hV with ⟨n, rfl⟩ | ⟨⟨n, a⟩, rfl⟩
    · cases n with
      | zero =>
        refine ⟨listOpen ⊤ ⊥, ?_⟩
        rintro (_ | _ | ⟨x, l⟩)
        · exact iff_of_false sat_none_listOpen nofun
        · exact iff_of_true (sat_nil_listOpen.2 sat_top) rfl
        · exact iff_of_false (fun h => not_sat_bot
            ((sat_cons_listOpen (A := A) (D := listDomain A)).1 h)) nofun
      | succ n =>
        refine ⟨listOpen ⊥ (tmul ⊤ (listSetOpen _ (isOpen_endsAt n))), ?_⟩
        rintro (_ | _ | ⟨x, l⟩)
        · exact iff_of_false sat_none_listOpen nofun
        · exact iff_of_false (hnil _ _) nofun
        · exact (hcons _ _ x l).trans (and_iff_right sat_top)
    · cases n with
      | zero =>
        refine ⟨listOpen ⊥ (tmul a ⊤), ?_⟩
        rintro (_ | _ | ⟨x, l⟩)
        · exact iff_of_false sat_none_listOpen nofun
        · exact iff_of_false (hnil _ _) nofun
        · refine (hcons _ _ x l).trans ((and_iff_left sat_top).trans ⟨fun h => ⟨x, rfl, h⟩, ?_⟩)
          rintro ⟨y, hy, hya⟩
          obtain rfl : x = y := Option.some_injective _ (Option.some_injective _ hy)
          exact hya
      | succ n =>
        refine ⟨listOpen ⊥ (tmul ⊤ (listSetOpen _ (isOpen_nthSat n a))), ?_⟩
        rintro (_ | _ | ⟨x, l⟩)
        · exact iff_of_false sat_none_listOpen nofun
        · exact iff_of_false (hnil _ _) nofun
        · exact (hcons _ _ x l).trans (and_iff_right sat_top)
  | univ => exact ⟨⊤, fun p => iff_of_true sat_top trivial⟩
  | inter V V' _ _ ih ih' =>
    obtain ⟨U, hU⟩ := ih
    obtain ⟨U', hU'⟩ := ih'
    exact ⟨U ⊓ U', fun p => sat_inf.trans (and_congr (hU p) (hU' p))⟩
  | sUnion 𝒱 _ ih =>
    choose U hU using ih
    refine ⟨sSup {W | ∃ V hV, U V hV = W}, fun p => (sat_sSup _).trans ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨V, hV, rfl⟩, hp⟩
      exact ⟨V, hV, (hU V hV p).1 hp⟩
    · rintro ⟨V, hV, hp⟩
      exact ⟨_, ⟨V, hV, rfl⟩, (hU V hV p).2 hp⟩

theorem isSpatial_listFunctor (hA : A.IsSpatial) (hc : A.IsLocallyCompact)
    {D : TopSystem.{u, u}} (hD : D.IsSpatial) : (listFunctor A D).IsSpatial :=
  ((isSpatial_ofSpace PUnit).add (hA.prod hD hc)).lift

/-- The domain of lists solves the domain equation `D ≅ ({nil} + A × D)⊥`. -/
noncomputable def listEquation (hA : A.IsSpatial) (hc : A.IsLocallyCompact) :
    Homeo (listDomain A) (listFunctor A (listDomain A)) :=
  have hF := isSpatial_listFunctor hA hc isSpatial_listDomain
  have hfold (V : (listDomain A).Ω) := exists_fold_open_list (isOpen_listDomain V)
  { hom := homOfSpatial isSpatial_listDomain ListPt.uncons
      (fun U => listSetOpen _ (isOpen_uncons U)) fun _ _ => Iff.rfl
    inv := homOfSpatial hF ListPt.ofOption (fun V => (hfold V).choose)
      fun p V => (hfold V).choose_spec p
    hom_inv := isSpatial_listDomain.hom_ext ListPt.ofOption_uncons
    inv_hom := hF.hom_ext ListPt.uncons_ofOption }

/-- The domain of lists over a spectral algebraic locale. -/
noncomputable def IsSpectralAlgebraic.listEquation (hA : A.IsSpectralAlgebraic) :
    Homeo (listDomain A) (listFunctor A (listDomain A)) :=
  TopSystem.listEquation hA.toIsSpectral.isSpatial hA.toIsSpectral.isLocallyCompact

theorem botList_listEquation (hA : A.IsSpatial) (hc : A.IsLocallyCompact) :
    botList (listEquation hA hc) = ListPt.bot := rfl

theorem nilList_listEquation (hA : A.IsSpatial) (hc : A.IsLocallyCompact) :
    nilList (listEquation hA hc) = ListPt.nil := rfl

theorem consList_listEquation (hA : A.IsSpatial) (hc : A.IsLocallyCompact) (x : A.pt)
    (l : ListPt A.pt) : consList (listEquation hA hc) x l = ListPt.cons x l := rfl

theorem foldr_cons_nil_length (xs : List A.pt) :
    (xs.foldr ListPt.cons ListPt.nil).1 xs.length = some none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- An infinite list satisfies no `□a`. -/
theorem not_sat_listBox_of_infinite (hA : A.IsSpatial) (hc : A.IsLocallyCompact) {l : ListPt A.pt}
    (hl : ∀ n, ∃ x, l.1 n = some (some x)) (a : A.Ω) :
    ¬ (listDomain A).sat l (listBox (listEquation hA hc) a) := fun h => by
  obtain ⟨xs, hxs, -⟩ := (sat_listBox_iff _).1 h
  obtain ⟨x, hx⟩ := hl xs.length
  have hn : l.1 xs.length = some none := hxs ▸ foldr_cons_nil_length xs
  cases hx.symm.trans hn

/-- In the domain of lists, every list, finite or not, satisfies `◇a` iff one of its elements
satisfies `a`. -/
theorem sat_listDia_iff (hA : A.IsSpatial) (hc : A.IsLocallyCompact) {l : ListPt A.pt} {a : A.Ω} :
    (listDomain A).sat l (listDia (listEquation hA hc) a) ↔ ∃ n, l ∈ nthSat n a := by
  set h := listEquation hA hc
  constructor
  · intro hl
    let W : (listDomain A).Ω := listSetOpen (⋃ n, nthSat n a)
      (let _ := listTopology A; isOpen_iUnion fun n => isOpen_nthSat n a)
    suffices listDia h a ≤ W from Set.mem_iUnion.1 (sat_listSetOpen.1 (sat_mono this hl))
    refine (listG h a).lfp_le (isSpatial_listDomain.le_of_forall_sat fun l hl => ?_)
    rw [listG_apply, map_sup] at hl
    refine Set.mem_iUnion.2 ?_
    rcases l.eq_bot_or_nil_or_cons with rfl | rfl | ⟨x, l, rfl⟩
    · exact (hl.elim (not_sat_botList_cons h) (not_sat_botList_cons h)).elim
    · exact (hl.elim (not_sat_nilList_cons h) (not_sat_nilList_cons h)).elim
    · rcases hl with hl | hl
      · exact ⟨0, x, rfl, ((sat_consList_cons h).1 hl).1⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (sat_listSetOpen.1 ((sat_consList_cons h).1 hl).2)
        exact ⟨n + 1, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing l with
    | zero =>
      obtain ⟨x, hx, hxa⟩ := hn
      rcases l.eq_bot_or_nil_or_cons with rfl | rfl | ⟨y, l, rfl⟩
      · cases hx
      · cases hx
      · obtain rfl : y = x := Option.some_injective _ (Option.some_injective _ hx)
        exact (sat_consList_dia h).2 (.inl hxa)
    | succ n ih =>
      rcases l.eq_bot_or_nil_or_cons with rfl | rfl | ⟨y, l, rfl⟩
      · obtain ⟨x, hx, _⟩ := hn
        cases hx
      · obtain ⟨x, hx, _⟩ := hn
        cases hx
      · exact (sat_consList_dia h).2 (.inr (ih hn))

end TopSystem

end TopologyViaLogic
