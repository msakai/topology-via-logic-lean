module

public import Mathlib.Order.FixedPoints
public import TopologyViaLogic.Chapter10.DomainEquations
public import TopologyViaLogic.Chapter11.PlotkinUnion

/-!
# Section 11.5, first part: sets implemented as lists

The domain of lists over `A` is a solution of the domain equation `D ≅ ({nil} + A × D)⊥`. We work
with an arbitrary solution, that is, with a system `D` and a homeomorphism
`h : D ≅ ({nil} + A × D)⊥`. On its opens we define `□a` and `◇a` as least fixpoints and show that
they satisfy the relations of the Plotkin power locale except `□true = true`
(Proposition 11.5.1). A solution is constructed in `TopologyViaLogic.Chapter11.ListDomain`.
-/

@[expose] public section

open Order TopologicalSpace

universe u v w u₁ v₁

namespace TopologyViaLogic

namespace TopSystem

variable {A : TopSystem.{u₁, v₁}} {D : TopSystem.{u, v}}

/-- The right hand side `({nil} + A × D)⊥` of the domain equation for lists. -/
def listFunctor (A : TopSystem.{u₁, v₁}) (D : TopSystem.{u, v}) :
    TopSystem.{max u₁ u, max v₁ v} := lift (add onePoint.{0} (prod A D))

/-- The open `(U, W)` of `{nil} + A × D`, as an open of the lifting. -/
def listOpen (U : onePoint.{0}.Ω) (W : Tensor A.Ω D.Ω) : (listFunctor A D).Ω :=
  liftOpen (D := add onePoint.{0} (prod A D)) (U, W)

theorem sat_none_listOpen {U : onePoint.{0}.Ω} {W : Tensor A.Ω D.Ω} :
    ¬ (listFunctor A D).sat none (listOpen U W) := not_sat_none_liftOpen

theorem sat_nil_listOpen {x : onePoint.{0}.pt} {U : onePoint.{0}.Ω} {W : Tensor A.Ω D.Ω} :
    (listFunctor A D).sat (some (.inl x)) (listOpen U W) ↔ onePoint.sat x U := Iff.rfl

theorem sat_cons_listOpen {x : A.pt} {l : D.pt} {U : onePoint.{0}.Ω} {W : Tensor A.Ω D.Ω} :
    (listFunctor A D).sat (some (.inr (x, l))) (listOpen U W) ↔ (prod A D).sat (x, l) W := Iff.rfl

theorem listOpen_inf (U U' : onePoint.{0}.Ω) (W W' : Tensor A.Ω D.Ω) :
    (listOpen U W ⊓ listOpen U' W' : (listFunctor A D).Ω) = listOpen (U ⊓ U') (W ⊓ W') :=
  (liftOpen_inf (D := add onePoint.{0} (prod A D)) (U, W) (U', W')).symm

theorem listOpen_sup (U U' : onePoint.{0}.Ω) (W W' : Tensor A.Ω D.Ω) :
    (listOpen U W ⊔ listOpen U' W' : (listFunctor A D).Ω) = listOpen (U ⊔ U') (W ⊔ W') := by
  let p : (add onePoint.{0} (prod A D)).Ω := (U, W)
  let q : (add onePoint.{0} (prod A D)).Ω := (U', W')
  have := liftOpen_sSup {p, q}
  rw [Set.image_pair, sSup_pair, sSup_pair] at this
  exact this.symm

theorem listOpen_bot : (listOpen ⊥ ⊥ : (listFunctor A D).Ω) = ⊥ :=
  liftOpen_bot (D := add onePoint.{0} (prod A D))

/-- `W ↦ (false, W)` preserves joins. -/
theorem listOpen_bot_sSup (S : Set (Tensor A.Ω D.Ω)) :
    (listOpen ⊥ (sSup S) : (listFunctor A D).Ω) = sSup (listOpen ⊥ '' S) := by
  have h (W : Tensor A.Ω D.Ω) (V : (listFunctor A D).Ω) : listOpen ⊥ W ≤ V ↔
      W ≤ (sndFrameHom onePoint.{0}.Ω (prod A D).Ω).comp (up (add onePoint.{0} (prod A D))).Ω V :=
    (liftOpen_adjoint (D := add onePoint.{0} (prod A D)) (⊥, W) V).trans
      (add_inr_adjoint (D := onePoint.{0}) (E := prod A D) W _)
  exact sSup_of_adjoint h S

section Solution

variable (h : Homeo D (listFunctor A D))

/-- The open `↑nil` of lists. -/
def nilOpen : D.Ω := h.hom.Ω (listOpen ⊤ ⊥)

/-- The open `a ⊗ γ` of lists: the head satisfies `a` and the tail satisfies `γ`. -/
def consOpen (a : A.Ω) (γ : D.Ω) : D.Ω := h.hom.Ω (listOpen ⊥ (tmul a γ))

theorem nil_inf_cons (a : A.Ω) (γ : D.Ω) : nilOpen h ⊓ consOpen h a γ = ⊥ := by
  rw [nilOpen, consOpen, ← map_inf, listOpen_inf, inf_bot_eq, bot_inf_eq, listOpen_bot, map_bot]

theorem cons_inf_cons (a b : A.Ω) (γ δ : D.Ω) :
    consOpen h a γ ⊓ consOpen h b δ = consOpen h (a ⊓ b) (γ ⊓ δ) := by
  rw [consOpen, consOpen, ← map_inf, listOpen_inf, inf_idem, tmul_inf_tmul]
  rfl

theorem cons_sup_left (a b : A.Ω) (γ : D.Ω) :
    consOpen h (a ⊔ b) γ = consOpen h a γ ⊔ consOpen h b γ := by
  rw [consOpen, consOpen, consOpen, ← map_sup, listOpen_sup, sup_idem, sup_tmul]

theorem cons_sup_right (a : A.Ω) (γ δ : D.Ω) :
    consOpen h a (γ ⊔ δ) = consOpen h a γ ⊔ consOpen h a δ := by
  rw [consOpen, consOpen, consOpen, ← map_sup, listOpen_sup, sup_idem, tmul_sup]

theorem cons_mono {a b : A.Ω} {γ δ : D.Ω} (hab : a ≤ b) (hγ : γ ≤ δ) :
    consOpen h a γ ≤ consOpen h b δ := by
  rw [← inf_eq_left, cons_inf_cons, inf_eq_left.2 hab, inf_eq_left.2 hγ]

theorem cons_bot_left (γ : D.Ω) : consOpen h ⊥ γ = ⊥ := by
  rw [consOpen, bot_tmul, listOpen_bot, map_bot]

theorem cons_bot_right (a : A.Ω) : consOpen h a ⊥ = ⊥ := by
  rw [consOpen, tmul_bot, listOpen_bot, map_bot]

theorem cons_sSup (a : A.Ω) (S : Set D.Ω) :
    consOpen h a (sSup S) = sSup (consOpen h a '' S) := by
  have : (⨆ γ ∈ S, tmul a γ : Tensor A.Ω D.Ω) = sSup (tmul a '' S) := sSup_image.symm
  rw [consOpen, tmul_sSup, this, listOpen_bot_sSup, map_sSup, Set.image_image, Set.image_image]
  rfl

/-- The function `Fₐ(γ) = ↑nil ∨ a ⊗ γ`. -/
def listF (a : A.Ω) : D.Ω →o D.Ω where
  toFun γ := nilOpen h ⊔ consOpen h a γ
  monotone' _ _ hγ := sup_le_sup_left (cons_mono h le_rfl hγ) _

/-- The function `Gₐ(γ) = a ⊗ true ∨ true ⊗ γ`. -/
def listG (a : A.Ω) : D.Ω →o D.Ω where
  toFun γ := consOpen h a ⊤ ⊔ consOpen h ⊤ γ
  monotone' _ _ hγ := sup_le_sup_left (cons_mono h le_rfl hγ) _

theorem listF_apply (a : A.Ω) (γ : D.Ω) : listF h a γ = nilOpen h ⊔ consOpen h a γ := rfl

theorem listG_apply (a : A.Ω) (γ : D.Ω) : listG h a γ = consOpen h a ⊤ ⊔ consOpen h ⊤ γ := rfl

/-- The open `□a = Fix Fₐ`: all elements of the (terminated) list satisfy `a`. -/
def listBox (a : A.Ω) : D.Ω := (listF h a).lfp

/-- The open `◇a = Fix Gₐ`: some element of the list satisfies `a`. -/
def listDia (a : A.Ω) : D.Ω := (listG h a).lfp

theorem listF_box (a : A.Ω) : listF h a (listBox h a) = listBox h a := (listF h a).map_lfp

theorem listG_dia (a : A.Ω) : listG h a (listDia h a) = listDia h a := (listG h a).map_lfp

/-- The Scott continuous functions `Fₐ` and `Gₐ` are of the form `γ ↦ c ∨ b ⊗ γ`, so their least
fixpoints are the joins of the iterates of `false`. -/
theorem lfp_eq_iSup_of_cons {f : D.Ω →o D.Ω} {c : D.Ω} {b : A.Ω}
    (hf : ∀ γ, f γ = c ⊔ consOpen h b γ) : f.lfp = ⨆ n : ℕ, f^[n] ⊥ := by
  apply le_antisymm
  · refine f.lfp_le ?_
    rw [hf, iSup, cons_sSup]
    refine sup_le (le_sSup_of_le ⟨1, rfl⟩ ?_) (sSup_le ?_)
    · change c ≤ f ⊥
      rw [hf]
      exact le_sup_left
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      refine le_sSup_of_le ⟨n + 1, rfl⟩ ?_
      change _ ≤ f^[n + 1] ⊥
      rw [Function.iterate_succ_apply', hf]
      exact le_sup_right
  · refine iSup_le fun n => ?_
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← f.map_lfp]
      exact f.monotone ih

/-- `□a = ⋁ₙ Fₐⁿ(false)`. -/
theorem listBox_eq_iSup (a : A.Ω) : listBox h a = ⨆ n : ℕ, (listF h a)^[n] ⊥ :=
  lfp_eq_iSup_of_cons h (listF_apply h a)

/-- `◇a = ⋁ₙ Gₐⁿ(false)`. -/
theorem listDia_eq_iSup (a : A.Ω) : listDia h a = ⨆ n : ℕ, (listG h a)^[n] ⊥ :=
  lfp_eq_iSup_of_cons h (listG_apply h a)

/-! ### The four identities in the proof of Proposition 11.5.1 -/

theorem listF_inf_listF (a b : A.Ω) (γ δ : D.Ω) :
    listF h a γ ⊓ listF h b δ = listF h (a ⊓ b) (γ ⊓ δ) := by
  rw [listF_apply, listF_apply, listF_apply, ← sup_inf_left, cons_inf_cons]

theorem listG_sup_listG (a b : A.Ω) (γ δ : D.Ω) :
    listG h a γ ⊔ listG h b δ = listG h (a ⊔ b) (γ ⊔ δ) := by
  rw [listG_apply, listG_apply, listG_apply, cons_sup_left, cons_sup_right, sup_sup_sup_comm]

theorem listF_inf_listG_le (a b : A.Ω) (γ δ : D.Ω) :
    listF h a γ ⊓ listG h b δ ≤ listG h (a ⊓ b) (γ ⊓ δ) := by
  rw [listF_apply, listG_apply, listG_apply, inf_sup_right, inf_sup_left, inf_sup_left,
    nil_inf_cons, nil_inf_cons, cons_inf_cons, cons_inf_cons]
  refine sup_le (by simp) (sup_le ?_ ?_)
  · exact (cons_mono h le_rfl le_top).trans le_sup_left
  · exact (cons_mono h le_top le_rfl).trans le_sup_right

theorem listF_sup_le (a b : A.Ω) (γ δ : D.Ω) :
    listF h (a ⊔ b) (γ ⊔ δ) ≤ listF h a γ ⊔ listG h b δ := by
  rw [listF_apply, listF_apply, listG_apply, cons_sup_left, cons_sup_right]
  refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) ?_)
  · exact le_sup_right.trans le_sup_left
  · exact (cons_mono h le_top le_rfl).trans (le_sup_right.trans le_sup_right)
  · exact (cons_mono h le_rfl le_top).trans (le_sup_left.trans le_sup_right)

/-- Proposition 11.5.1: the opens `□a` and `◇a` of lists satisfy the relations of the Plotkin power
locale, except `□true = true`. This holds for all opens `a` of an arbitrary system `A`. -/
theorem plotkinModel_list : PlotkinModel (listBox h) (listDia h) := by
  have box_mono {a b : A.Ω} (hab : a ≤ b) : listBox h a ≤ listBox h b :=
    OrderHom.lfp.monotone fun γ => sup_le_sup_left (cons_mono h hab (le_refl γ)) _
  have dia_mono {a b : A.Ω} (hab : a ≤ b) : listDia h a ≤ listDia h b :=
    OrderHom.lfp.monotone fun γ => sup_le_sup_right (cons_mono h hab le_rfl) _
  refine ⟨fun a b => le_antisymm (le_inf (box_mono inf_le_left) (box_mono inf_le_right)) ?_,
    ?_, fun a b => le_antisymm ?_ (sup_le (dia_mono le_sup_left) (dia_mono le_sup_right)),
    fun a b => ?_, fun a b => ?_⟩
  · rw [← le_himp_iff]
    refine (listF h a).lfp_le ?_
    rw [le_himp_iff]
    calc
      _ = listF h a (listBox h b ⇨ listBox h (a ⊓ b)) ⊓ listF h b (listBox h b) := by
        rw [listF_box h b]
      _ = _ := listF_inf_listF h a b _ _
      _ ≤ listF h (a ⊓ b) (listBox h (a ⊓ b)) := (listF h (a ⊓ b)).monotone himp_inf_le
      _ = _ := listF_box h (a ⊓ b)
  · refine le_bot_iff.1 ((listG h ⊥).lfp_le ?_)
    rw [listG_apply, cons_bot_left, cons_bot_right, sup_idem]
  · refine (listG h (a ⊔ b)).lfp_le ?_
    rw [← listG_sup_listG, listG_dia, listG_dia]
  · refine (listF h (a ⊔ b)).lfp_le ((listF_sup_le h a b _ _).trans ?_)
    rw [listF_box, listG_dia]
  · rw [← le_himp_iff]
    refine (listF h a).lfp_le ?_
    rw [le_himp_iff]
    calc
      _ = listF h a (listDia h b ⇨ listDia h (a ⊓ b)) ⊓ listG h b (listDia h b) := by
        rw [listG_dia h b]
      _ ≤ _ := listF_inf_listG_le h a b _ _
      _ ≤ listG h (a ⊓ b) (listDia h (a ⊓ b)) := (listG h (a ⊓ b)).monotone himp_inf_le
      _ = _ := listG_dia h (a ⊓ b)

/-! ### Points -/

/-- The unterminated empty list `⊥`. -/
def botList : D.pt := h.inv.pt none

/-- The list `nil`. -/
def nilList : D.pt := h.inv.pt (some (.inl ⟨⟩))

/-- The list `x :: l`. -/
def consList (x : A.pt) (l : D.pt) : D.pt := h.inv.pt (some (.inr (x, l)))

theorem list_cases (z : D.pt) : z = botList h ∨ z = nilList h ∨ ∃ x l, z = consList h x l := by
  rw [← h.inv_pt_hom_pt z]
  rcases h.hom.pt z with _ | ⟨⟨⟩⟩ | ⟨x, l⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨x, l, rfl⟩)]

theorem sat_inv_pt {p : (listFunctor A D).pt} {U : (listFunctor A D).Ω} :
    D.sat (h.inv.pt p) (h.hom.Ω U) ↔ (listFunctor A D).sat p U := by
  rw [h.hom.sat_iff, h.hom_pt_inv_pt]

theorem not_sat_botList_listF (a : A.Ω) (γ : D.Ω) : ¬ D.sat (botList h) (listF h a γ) := by
  rw [listF_apply, nilOpen, consOpen, ← map_sup, listOpen_sup]
  exact fun hx => sat_none_listOpen ((sat_inv_pt h).1 hx)

theorem sat_nilList_listF (a : A.Ω) (γ : D.Ω) : D.sat (nilList h) (listF h a γ) :=
  sat_mono le_sup_left ((sat_inv_pt h).2 (sat_nil_listOpen.2 sat_top))

theorem sat_consList_cons {x : A.pt} {l : D.pt} {a : A.Ω} {γ : D.Ω} :
    D.sat (consList h x l) (consOpen h a γ) ↔ A.sat x a ∧ D.sat l γ :=
  (sat_inv_pt h).trans (sat_cons_listOpen.trans (prod_sat_tmul x l a γ))

theorem not_sat_consList_nil {x : A.pt} {l : D.pt} : ¬ D.sat (consList h x l) (nilOpen h) :=
  fun hx => not_sat_bot ((sat_cons_listOpen (A := A)).1 ((sat_inv_pt h).1 hx))

theorem not_sat_nilList_cons {a : A.Ω} {γ : D.Ω} : ¬ D.sat (nilList h) (consOpen h a γ) :=
  fun hx => not_sat_bot ((sat_nil_listOpen (A := A)).1 ((sat_inv_pt h).1 hx))

theorem not_sat_botList_cons {a : A.Ω} {γ : D.Ω} : ¬ D.sat (botList h) (consOpen h a γ) :=
  fun hx => sat_none_listOpen ((sat_inv_pt h).1 hx)

theorem not_sat_botList_box (a : A.Ω) : ¬ D.sat (botList h) (listBox h a) := by
  rw [← listF_box]
  exact not_sat_botList_listF h a _

theorem sat_nilList_box (a : A.Ω) : D.sat (nilList h) (listBox h a) := by
  rw [← listF_box]
  exact sat_nilList_listF h a _

theorem sat_consList_box {x : A.pt} {l : D.pt} {a : A.Ω} :
    D.sat (consList h x l) (listBox h a) ↔ A.sat x a ∧ D.sat l (listBox h a) := by
  conv_lhs => rw [← listF_box, listF_apply]
  rw [map_sup]
  exact (or_iff_right (not_sat_consList_nil h)).trans (sat_consList_cons h)

theorem not_sat_botList_dia (a : A.Ω) : ¬ D.sat (botList h) (listDia h a) := by
  rw [← listG_dia, listG_apply, map_sup]
  exact not_or.2 ⟨not_sat_botList_cons h, not_sat_botList_cons h⟩

theorem not_sat_nilList_dia (a : A.Ω) : ¬ D.sat (nilList h) (listDia h a) := by
  rw [← listG_dia, listG_apply, map_sup]
  exact not_or.2 ⟨not_sat_nilList_cons h, not_sat_nilList_cons h⟩

theorem sat_consList_dia {x : A.pt} {l : D.pt} {a : A.Ω} :
    D.sat (consList h x l) (listDia h a) ↔ A.sat x a ∨ D.sat l (listDia h a) := by
  conv_lhs => rw [← listG_dia, listG_apply]
  rw [map_sup]
  refine (or_congr (sat_consList_cons h) (sat_consList_cons h)).trans ?_
  rw [and_iff_left sat_top, and_iff_right sat_top]

/-- Proposition 11.5.1: `□true` is not `true`, because `⊥` does not satisfy it. -/
theorem listBox_top_ne_top : listBox h ⊤ ≠ ⊤ := fun htop =>
  not_sat_botList_box h ⊤ (htop ▸ sat_top)

/-- A terminated list satisfies `□a` iff all its elements satisfy `a`. -/
theorem sat_foldr_box {xs : List A.pt} {a : A.Ω} :
    D.sat (xs.foldr (consList h) (nilList h)) (listBox h a) ↔ ∀ x ∈ xs, A.sat x a := by
  induction xs with
  | nil => simpa using sat_nilList_box h a
  | cons x xs ih => rw [List.foldr_cons, sat_consList_box, ih, List.forall_mem_cons]

/-- A list satisfies `□a` iff it is finite and terminated and all its elements satisfy `a`. In
particular no infinite list satisfies `□a`. -/
theorem sat_listBox_iff {l : D.pt} {a : A.Ω} : D.sat l (listBox h a) ↔
    ∃ xs : List A.pt, l = xs.foldr (consList h) (nilList h) ∧ ∀ x ∈ xs, A.sat x a := by
  constructor
  · rw [listBox_eq_iSup, map_iSup, iSup_Prop_eq]
    rintro ⟨n, hn⟩
    induction n generalizing l with
    | zero => exact (not_sat_bot hn).elim
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hn
      rcases list_cases h l with rfl | rfl | ⟨x, l, rfl⟩
      · exact (not_sat_botList_listF h a _ hn).elim
      · exact ⟨[], rfl, by simp⟩
      · rw [listF_apply, map_sup] at hn
        obtain ⟨hx, hl⟩ := (sat_consList_cons h).1 (hn.resolve_left (not_sat_consList_nil h))
        obtain ⟨xs, rfl, hxs⟩ := ih hl
        exact ⟨x :: xs, rfl, List.forall_mem_cons.2 ⟨hx, hxs⟩⟩
  · rintro ⟨xs, rfl, hxs⟩
    exact (sat_foldr_box h).2 hxs

/-- `□true` means that the list is finite and terminated. -/
theorem sat_listBox_top_iff {l : D.pt} : D.sat l (listBox h ⊤) ↔
    ∃ xs : List A.pt, l = xs.foldr (consList h) (nilList h) :=
  (sat_listBox_iff h).trans (exists_congr fun _ => and_iff_left fun _ _ => sat_top)

/-- `□false` means that the list is `nil`. -/
theorem sat_listBox_bot_iff {l : D.pt} : D.sat l (listBox h ⊥) ↔ l = nilList h := by
  refine ⟨fun hl => ?_, fun hl => hl ▸ sat_nilList_box h ⊥⟩
  obtain ⟨_ | ⟨x, xs⟩, rfl, hxs⟩ := (sat_listBox_iff h).1 hl
  · rfl
  · exact (not_sat_bot (hxs x List.mem_cons_self)).elim

/-- `◇true` means that the list has an element, that is, it is neither `⊥` nor `nil`. -/
theorem sat_listDia_top_iff {l : D.pt} :
    D.sat l (listDia h ⊤) ↔ l ≠ botList h ∧ l ≠ nilList h := by
  constructor
  · intro hl
    exact ⟨fun e => not_sat_botList_dia h ⊤ (e ▸ hl), fun e => not_sat_nilList_dia h ⊤ (e ▸ hl)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, l, rfl⟩ := ((list_cases h l).resolve_left h1).resolve_left h2
    exact (sat_consList_dia h).2 (.inl sat_top)

/-- An unterminated finite list satisfies no `□a`. -/
theorem not_sat_foldr_box {xs : List A.pt} {a : A.Ω} :
    ¬ D.sat (xs.foldr (consList h) (botList h)) (listBox h a) := by
  induction xs with
  | nil => exact not_sat_botList_box h a
  | cons x xs ih =>
    rw [List.foldr_cons, sat_consList_box]
    exact fun hx => ih hx.2

/-- A finite list, terminated or not, satisfies `◇a` iff one of its elements satisfies `a`. -/
theorem sat_foldr_dia {xs : List A.pt} {a : A.Ω} {e : D.pt} (he : e = nilList h ∨ e = botList h) :
    D.sat (xs.foldr (consList h) e) (listDia h a) ↔ ∃ x ∈ xs, A.sat x a := by
  induction xs with
  | nil =>
    refine iff_of_false ?_ (by simp)
    rcases he with rfl | rfl
    exacts [not_sat_nilList_dia h a, not_sat_botList_dia h a]
  | cons x xs ih => rw [List.foldr_cons, sat_consList_dia, ih, List.exists_mem_cons_iff]

end Solution

end TopSystem

end TopologyViaLogic
