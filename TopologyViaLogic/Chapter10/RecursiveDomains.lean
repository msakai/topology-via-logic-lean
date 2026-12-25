module

public import TopologyViaLogic.Chapter10.SFP

/-!
# Chapter 10, Exercises 15 and 16: solving domain equations

A `DomainFunctor` is a construction on topological systems that acts on pairs of maps in opposite
directions, covariantly in the first and contravariantly in the second. This accommodates the
function space `[D → D]`, in which `D` occurs on both sides. Such a construction acts on
embedding-projection pairs. Continuity (condition (v) of Exercise 15) is expressed as in Exercise
16, by preservation of directed joins of maps.

For a functor that maps a class of locales closed under bilimits to itself, and whose values have a
bottom, we construct `F.solution` as the bilimit of `1 → F(1) → F(F(1)) → ⋯`, and show that it is
an initial solution of the domain equation `D ≅ F(D)`. In particular, `D ≅ [D → D]⊥` has a solution
that is a Scott domain, and every equation built from liftings, products, disjoint sums and function
spaces with an outermost lifting has a strongly algebraic solution.

The book states the exercises for dcpos with their Scott topologies. We work with classes of locales
instead, and do not formalize Exercise 14, the bilimit in the category of dcpos.
-/

@[expose] public section

open Order TopologicalSpace

universe u u₁ v₁

namespace TopologyViaLogic

open TopSystem

section Point

variable {E : TopSystem.{u₁, v₁}}

/-- The one-point locale. -/
abbrev pointLocale : TopSystem.{u, u} := ofSpace PUnit.{u + 1}

/-- The point of the one-point locale. -/
def star : pointLocale.{u}.pt := PUnit.unit

theorem finite_pointLocale : Finite pointLocale.{u}.Ω :=
  inferInstanceAs (Finite (Opens PUnit.{u + 1}))

theorem isLocalic_pointLocale : pointLocale.{u}.IsLocalic :=
  isLocalic_ofSpace_iff.2 isSober_of_t2

theorem isStronglyAlgebraic_pointLocale : pointLocale.{u}.IsStronglyAlgebraic :=
  have := finite_pointLocale.{u}
  isLocalic_pointLocale.isStronglyAlgebraic_of_finite

/-- The map from the one-point locale with value `y`. -/
def pointMap (y : E.pt) : Hom pointLocale.{u} E := constHom (isSpatial_ofSpace _) y

theorem pointLocale_eq_top {U : pointLocale.{u}.Ω} (h : pointLocale.{u}.sat star U) :
    U = ⊤ := top_le_iff.1 ((isSpatial_ofSpace PUnit.{u + 1}).le_of_forall_sat fun _ _ => h)

theorem pointLocale_eq_bot {U : pointLocale.{u}.Ω} (h : ¬ pointLocale.{u}.sat star U) :
    U = ⊥ := le_bot_iff.1 <|
  (isSpatial_ofSpace PUnit.{u + 1}).le_of_forall_sat fun _ hx => (h hx).elim

/-- The map to the one-point locale. -/
noncomputable def toPoint (E : TopSystem.{u₁, v₁}) : Hom E pointLocale.{u} :=
  isLocalic_pointLocale.homOf
    { toFun := fun U => sSup {a | pointLocale.{u}.sat star U ∧ a = ⊤}
      map_top' := top_le_iff.1 (le_sSup ⟨sat_top, rfl⟩)
      map_inf' := fun U V => by
        simp only [sat_inf]
        by_cases hU : pointLocale.{u}.sat star U <;>
          by_cases hV : pointLocale.{u}.sat star V <;> simp only [hU, hV] <;> simp
      map_sSup' := fun S => by
        refine le_antisymm (sSup_le ?_) (sSup_le ?_)
        · rintro _ ⟨h, rfl⟩
          obtain ⟨U, hU, h⟩ := (sat_sSup S).1 h
          exact le_sSup_of_le ⟨U, hU, rfl⟩ (le_sSup ⟨h, rfl⟩)
        · rintro _ ⟨U, hU, rfl⟩
          exact sSup_le_sSup fun a ha => ⟨(sat_sSup S).2 ⟨U, hU, ha.1⟩, ha.2⟩ }

theorem hom_pointLocale_ext {f g : Hom E pointLocale.{u}} : f = g :=
  isLocalic_pointLocale.hom_ext fun U => by
    by_cases h : pointLocale.{u}.sat star U
    · rw [pointLocale_eq_top h, map_top, map_top]
    · rw [pointLocale_eq_bot h, map_bot, map_bot]

/-- Exercise 15: a bottom gives a reflective embedding of the one-point locale. -/
theorem TopSystem.IsBottom.isEP_pointMap {y : E.pt} (hy : E.IsBottom y) :
    IsEP (pointMap.{u} y) (toPoint E) where
  emb_proj := hom_pointLocale_ext
  proj_emb b := by
    by_cases h : b = ⊤
    · rw [h]
      exact le_top
    · have : (pointMap.{u} y).Ω b = ⊥ := pointLocale_eq_bot fun hx =>
        h ((hy b).1 (((pointMap.{u} y).sat_iff _ b).1 hx))
      change (toPoint E).Ω ((pointMap.{u} y).Ω b) ≤ b
      rw [this, map_bot]
      exact bot_le

/-- Exercise 15: a reflective embedding of the one-point locale is unique. -/
theorem isEP_point_unique (hE : T0Space E.pt) {i i' : Hom pointLocale.{u} E}
    {p p' : Hom E pointLocale.{u}} (h : IsEP i p) (h' : IsEP i' p') : i = i' := by
  obtain rfl : p = p' := hom_pointLocale_ext
  exact h.emb_unique hE h'

end Point

/-- A class of locales that is closed under bilimits of sequences and contains the one-point
locale. -/
structure BilimitClass (P : TopSystem.{u, u} → Prop) : Prop where
  localic : ∀ {D}, P D → D.IsLocalic
  point : P pointLocale
  bilimit : ∀ {S : EPSystem.{u, u} ℕ} {T : TopSystem.{u, u}} {j : ∀ n, Hom (S.obj n) T}
    {q : ∀ n, Hom T (S.obj n)}, IsBilimit S j q → T.IsLocalic → (∀ n, P (S.obj n)) → P T

theorem bilimitClass_isLocalic : BilimitClass.{u} IsLocalic :=
  ⟨id, isLocalic_pointLocale, fun _ h _ => h⟩

theorem bilimitClass_isSpectralAlgebraic : BilimitClass.{u} IsSpectralAlgebraic :=
  ⟨fun h => h.localic, isStronglyAlgebraic_pointLocale.toIsSpectralAlgebraic,
    fun h => h.isSpectralAlgebraic⟩

theorem bilimitClass_isStronglyAlgebraic : BilimitClass.{u} IsStronglyAlgebraic :=
  ⟨fun h => h.localic, isStronglyAlgebraic_pointLocale, fun h => h.isStronglyAlgebraic⟩

theorem isScottDomain_pointLocale : pointLocale.{u}.IsScottDomain := by
  refine ⟨isStronglyAlgebraic_pointLocale.toIsSpectralAlgebraic, fun T _ => ?_⟩
  by_cases h : pointLocale.{u}.sat star (T.inf id)
  · refine .inl fun C hC => ?_
    obtain ⟨V, hV, hx⟩ := (sat_sSup C).1 (sat_mono hC h)
    exact ⟨V, hV, (pointLocale_eq_top hx).symm ▸ le_top⟩
  · exact .inr (pointLocale_eq_bot h)

theorem bilimitClass_isScottDomain : BilimitClass.{u} IsScottDomain :=
  ⟨fun h => h.localic, isScottDomain_pointLocale, fun h => h.isScottDomain⟩

/-- A continuous functor on topological systems and embedding-projection pairs. -/
structure DomainFunctor where
  /-- The action on systems. -/
  obj : TopSystem.{u, u} → TopSystem.{u, u}
  /-- The action on pairs of maps in opposite directions. -/
  map : ∀ {D E}, Hom D E → Hom E D → Hom (obj D) (obj E)
  map_id : ∀ D, map (Hom.id D) (Hom.id D) = Hom.id (obj D)
  map_comp : ∀ {D E G} (i : Hom D E) (j : Hom E G) (q : Hom G E) (p : Hom E D),
    map (i ⨾ j) (q ⨾ p) = map i p ⨾ map j q
  map_mono : ∀ {D E} {i i' : Hom D E} {p p' : Hom E D}, i ≤ i' → p ≤ p' → map i p ≤ map i' p'
  map_join : ∀ {D E} {i : ℕ → Hom D E} {p : ℕ → Hom E D} {i' : Hom D E} {p' : Hom E D},
    Monotone i → Monotone p → IsHomJoin i i' → IsHomJoin p p' →
      IsHomJoin (fun n => map (i n) (p n)) (map i' p')

namespace DomainFunctor

variable (F : DomainFunctor.{u})

/-- Exercise 15 (ii): the action on embedding-projection pairs. -/
theorem isEP {D E : TopSystem.{u, u}} {i : Hom D E} {p : Hom E D} (h : IsEP i p) :
    IsEP (F.map i p) (F.map p i) where
  emb_proj := by rw [← F.map_comp, h.emb_proj, F.map_id]
  proj_emb := by
    rw [← F.map_comp, ← F.map_id]
    exact F.map_mono h.proj_emb h.proj_emb

/-- The action on homeomorphisms. -/
def mapHomeo {D E : TopSystem.{u, u}} (e : Homeo D E) : Homeo (F.obj D) (F.obj E) :=
  ⟨F.map e.hom e.inv, F.map e.inv e.hom, by rw [← F.map_comp, e.hom_inv, F.map_id],
    by rw [← F.map_comp, e.inv_hom, F.map_id]⟩

section Combinators

/-- The identity functor. -/
def ident : DomainFunctor.{u} where
  obj D := D
  map i _ := i
  map_id _ := rfl
  map_comp _ _ _ _ := rfl
  map_mono h _ := h
  map_join _ _ h _ := h

/-- A constant functor. -/
def const (A : TopSystem.{u, u}) : DomainFunctor.{u} where
  obj _ := A
  map _ _ := Hom.id A
  map_id _ := rfl
  map_comp _ _ _ _ := rfl
  map_mono _ _ := le_rfl
  map_join _ _ _ _ := isHomJoin_const _

/-- The lifting of a functor. -/
def lifting : DomainFunctor.{u} where
  obj D := lift (F.obj D)
  map i p := liftMap (F.map i p)
  map_id D := by rw [F.map_id, liftMap_id]
  map_comp i j q p := by rw [F.map_comp, liftMap_comp]
  map_mono h h' := liftMap_mono (F.map_mono h h')
  map_join hi hp h h' := (F.map_join hi hp h h').liftMap

/-- The product of two functors. -/
def times (G : DomainFunctor.{u}) : DomainFunctor.{u} where
  obj D := prod (F.obj D) (G.obj D)
  map i p := prodMap (F.map i p) (G.map i p)
  map_id D := by rw [F.map_id, G.map_id, prodMap_id]
  map_comp i j q p := by rw [F.map_comp, G.map_comp, prodMap_comp]
  map_mono h h' := prodMap_mono (F.map_mono h h') (G.map_mono h h')
  map_join hi hp h h' := .prodMap (fun _ _ hab => F.map_mono (hi hab) (hp hab))
    (fun _ _ hab => G.map_mono (hi hab) (hp hab)) (F.map_join hi hp h h') (G.map_join hi hp h h')

/-- The disjoint sum of two functors. -/
def plus (G : DomainFunctor.{u}) : DomainFunctor.{u} where
  obj D := add (F.obj D) (G.obj D)
  map i p := addMap (F.map i p) (G.map i p)
  map_id D := by rw [F.map_id, G.map_id, addMap_id]
  map_comp i j q p := by rw [F.map_comp, G.map_comp, addMap_comp]
  map_mono h h' := addMap_mono (F.map_mono h h') (G.map_mono h h')
  map_join hi hp h h' := .addMap (F.map_join hi hp h h') (G.map_join hi hp h h')

/-- The function space of two functors, the last part of Exercise 16. -/
def arrow (G : DomainFunctor.{u}) : DomainFunctor.{u} where
  obj D := funSpace (F.obj D) (G.obj D)
  map i p := funMap (F.map p i) (G.map i p)
  map_id D := by rw [F.map_id, G.map_id, funMap_id]
  map_comp i j q p := by rw [F.map_comp, G.map_comp, funMap_comp]
  map_mono h h' := funMap_mono (F.map_mono h' h) (G.map_mono h h')
  map_join hi hp h h' := .funMap (fun _ _ hab => F.map_mono (hp hab) (hi hab))
    (fun _ _ hab => G.map_mono (hi hab) (hp hab)) (F.map_join hp hi h' h) (G.map_join hi hp h h')

end Combinators

/-- The hypotheses of Exercise 15: `F` acts on the class `P`, and its values there have a
bottom. -/
structure Solvable (P : TopSystem.{u, u} → Prop) : Prop where
  obj_mem : ∀ {D}, P D → P (F.obj D)
  exists_isBottom : ∀ {D}, P D → ∃ x, (F.obj D).IsBottom x

/-- The iterates `Fⁿ(1)`. -/
def iter : ℕ → TopSystem.{u, u}
  | 0 => pointLocale
  | n + 1 => F.obj (iter n)

/-- The embeddings and projections between successive iterates. The first embedding is given by a
point `y` of `F(1)`. -/
noncomputable def step (y : (F.obj pointLocale).pt) :
    ∀ n, Hom (F.iter n) (F.iter (n + 1)) × Hom (F.iter (n + 1)) (F.iter n)
  | 0 => (pointMap y, toPoint _)
  | n + 1 => (F.map (step y n).1 (step y n).2, F.map (step y n).2 (step y n).1)

variable {F} {y : (F.obj pointLocale).pt} (hy : (F.obj pointLocale).IsBottom y)

include hy in
theorem isEP_step (n : ℕ) : IsEP (F.step y n).1 (F.step y n).2 := by
  induction n with
  | zero => exact hy.isEP_pointMap
  | succ n ih => exact F.isEP ih

/-- Exercise 15: the diagram `1 → F(1) → F(F(1)) → ⋯`. -/
noncomputable def system : EPSystem.{u, u} ℕ := .ofSeq (isEP_step hy)

/-- Exercise 15: the bilimit of the diagram. -/
noncomputable def solution : TopSystem.{u, u} := (system hy).lim

section Cone

variable {E : TopSystem.{u, u}}

/-- The maps between the iterates and a solution `E` of the domain equation with bottom `z`. -/
noncomputable def cone (a : Homeo E (F.obj E)) (z : E.pt) :
    ∀ n, Hom (F.iter n) E × Hom E (F.iter n)
  | 0 => (pointMap z, toPoint E)
  | n + 1 => (F.map (cone a z n).1 (cone a z n).2 ⨾ a.inv,
      a.hom ⨾ F.map (cone a z n).2 (cone a z n).1)

variable {a : Homeo E (F.obj E)} {z : E.pt}

theorem isEP_cone (hz : E.IsBottom z) (n : ℕ) : IsEP (cone a z n).1 (cone a z n).2 := by
  induction n with
  | zero => exact hz.isEP_pointMap
  | succ n ih => exact (F.isEP ih).trans a.symm.isEP

include hy in
theorem step_cone (hE : E.IsLocalic) (hz : E.IsBottom z) (n : ℕ) :
    (F.step y n).1 ⨾ (cone a z (n + 1)).1 = (cone a z n).1 ∧
      (cone a z (n + 1)).2 ⨾ (F.step y n).2 = (cone a z n).2 := by
  induction n with
  | zero => exact ⟨isEP_point_unique hE.t0Space
      ((isEP_step hy 0).trans (isEP_cone hz 1)) (isEP_cone hz 0), hom_pointLocale_ext⟩
  | succ n ih =>
    have h1 := F.map_comp (F.step y n).1 (cone a z (n + 1)).1 (cone a z (n + 1)).2 (F.step y n).2
    have h2 := F.map_comp (cone a z (n + 1)).2 (F.step y n).2 (F.step y n).1 (cone a z (n + 1)).1
    rw [ih.1, ih.2] at h1 h2
    exact ⟨congrArg (· ⨾ a.inv) h1.symm, congrArg (a.hom ⨾ ·) h2.symm⟩

/-- A solution of the domain equation is the bilimit of the iterates as soon as its identity is
the join of the maps that go through the iterates. -/
theorem isBilimit_cone (hE : E.IsLocalic) (hz : E.IsBottom z)
    (H : IsHomJoin (fun n => (cone a z n).2 ⨾ (cone a z n).1) (Hom.id E)) :
    IsBilimit (system hy) (fun n => (cone a z n).1) (fun n => (cone a z n).2) :=
  EPSystem.isBilimit_ofSeq (isEP_step hy) (isEP_cone hz) (fun n => (step_cone hy hE hz n).1)
    (fun n => (step_cone hy hE hz n).2) H

/-- The maps through the iterates are obtained recursively from the constant map to the bottom. -/
theorem cone_idem_succ (n : ℕ) : (cone a z (n + 1)).2 ⨾ (cone a z (n + 1)).1 =
    a.hom ⨾ F.map ((cone a z n).2 ⨾ (cone a z n).1) ((cone a z n).2 ⨾ (cone a z n).1) ⨾ a.inv := by
  rw [F.map_comp]
  rfl

/-- The compatibility of the maps through the iterates with the domain equation. -/
theorem cone_succ_hom (n : ℕ) :
    (cone a z (n + 1)).1 ⨾ a.hom = F.map (cone a z n).1 (cone a z n).2 :=
  congrArg (F.map (cone a z n).1 (cone a z n).2 ⨾ ·) a.inv_hom

include hy in
theorem monotone_cone_idem (hE : E.IsLocalic) (hz : E.IsBottom z) :
    Monotone fun n => (cone a z n).2 ⨾ (cone a z n).1 := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := step_cone (a := a) hy hE hz n
  rw [← h.1, ← h.2]
  exact Hom.andThen_mono (Hom.andThen_mono (le_refl (cone a z (n + 1)).2) (isEP_step hy n).proj_emb)
    (le_refl (cone a z (n + 1)).1)

end Cone

section Solution

variable {P : TopSystem.{u, u} → Prop} (hP : BilimitClass P) (hF : F.Solvable P)

include hP hF

theorem iter_mem (n : ℕ) : P (F.iter n) := by
  induction n with
  | zero => exact hP.point
  | succ n ih => exact hF.obj_mem ih

theorem isLocalic_solution : (solution hy).IsLocalic :=
  InvSystem.isLocalic_lim (S := (system hy).toInvSystem) fun n => hP.localic (iter_mem hP hF n)

/-- Exercise 15: the solution is in the class `P`. -/
theorem solution_mem : P (solution hy) :=
  hP.bilimit (EPSystem.isBilimit_lim (S := system hy)) (isLocalic_solution hy hP hF)
    (iter_mem hP hF)

section Initial

variable {L : TopSystem.{u, u}} {j : ∀ n, Hom (F.iter n) L} {q : ∀ n, Hom L (F.iter n)}
  (hL : IsBilimit (system hy) j q) (hLP : P L)

include hL

omit hP hF in
theorem step_emb (n : ℕ) : (F.step y n).1 ⨾ j (n + 1) = j n :=
  (congrArg (· ⨾ j (n + 1)) (EPSystem.seqEmb_self_succ (fun n => (F.step y n).1) n)).symm.trans
    (hL.emb_comp (Nat.le_succ n))

omit hP hF in
theorem proj_step (n : ℕ) : q (n + 1) ⨾ (F.step y n).2 = q n :=
  (congrArg (q (n + 1) ⨾ ·) (InvSystem.seqProj_self_succ (fun n => (F.step y n).2) n)).symm.trans
    (hL.proj_comp (Nat.le_succ n))

include hLP

/-- Exercise 15: if `D` is a bilimit of the iterates then so is `F(D)`, hence `D ≅ F(D)`. The
homeomorphism is compatible with the embeddings of the iterates. -/
theorem exists_homeo_of_isBilimit :
    ∃ h : Homeo L (F.obj L), ∀ n, j (n + 1) ⨾ h.hom = F.map (j n) (q n) := by
  have hFL := hF.obj_mem hLP
  obtain ⟨z, hz⟩ := hF.exists_isBottom hLP
  have hjq (n) : IsEP (j n) (q n) := hL.isEP n
  let j' : ∀ n, Hom (F.iter n) (F.obj L)
    | 0 => pointMap z
    | n + 1 => F.map (j n) (q n)
  let q' : ∀ n, Hom (F.obj L) (F.iter n)
    | 0 => toPoint _
    | n + 1 => F.map (q n) (j n)
  have hjq' (n) : IsEP (j' n) (q' n) := by
    cases n with
    | zero => exact hz.isEP_pointMap
    | succ n => exact F.isEP (hjq n)
  have hB : IsBilimit (system hy) j' q' := by
    refine EPSystem.isBilimit_ofSeq (isEP_step hy) hjq' (fun n => ?_) (fun n => ?_) ?_
    · cases n with
      | zero =>
        have h0 := (isEP_step hy 0).trans (hjq' 1)
        exact isEP_point_unique (hP.localic hFL).t0Space h0 (hjq' 0)
      | succ n =>
        change F.map (F.step y n).1 (F.step y n).2 ⨾ F.map (j (n + 1)) (q (n + 1)) =
          F.map (j n) (q n)
        rw [← F.map_comp, step_emb hy hL, proj_step hy hL]
    · cases n with
      | zero => exact hom_pointLocale_ext
      | succ n =>
        change F.map (q (n + 1)) (j (n + 1)) ⨾ F.map (F.step y n).2 (F.step y n).1 =
          F.map (q n) (j n)
        rw [← F.map_comp, step_emb hy hL, proj_step hy hL]
    · have hm : Monotone fun n => q n ⨾ j n := hL.monotone_idem
      have hJ : IsHomJoin (fun n => q n ⨾ j n) (Hom.id L) := hL.join
      have H := F.map_join hm hm hJ hJ
      rw [F.map_id] at H
      refine .of_le (fun n => (hjq' n).proj_emb) fun U => (H U).le.trans (iSup_le fun n => ?_)
      have h1 : F.map (q n ⨾ j n) (q n ⨾ j n) = q' (n + 1) ⨾ j' (n + 1) :=
        F.map_comp (q n) (j n) (q n) (j n)
      exact (DFunLike.congr_fun (congrArg Hom.Ω h1) U).le.trans
        (le_iSup (fun n => (q' n ⨾ j' n).Ω U) (n + 1))
  obtain ⟨h, hh⟩ := hL.exists_homeo hB (hP.localic hLP) (hP.localic hFL)
  exact ⟨h, fun n => (hh (n + 1)).1⟩

/-- Exercise 15: the bilimit is an initial solution. For every solution `E` of the domain equation
in the class there is exactly one reflective embedding of `D` in `E` that is compatible with the
homeomorphisms. -/
theorem existsUnique_of_isBilimit {h : Homeo L (F.obj L)}
    (hh : ∀ n, j (n + 1) ⨾ h.hom = F.map (j n) (q n)) {E : TopSystem.{u, u}}
    (a : Homeo E (F.obj E)) (hE : P E) :
    ∃! f : Hom L E, ∃ g, IsEP f g ∧ f ⨾ a.hom = h.hom ⨾ F.map f g := by
  have hLl := hP.localic hLP
  have hEl := hP.localic hE
  have hFE := hP.localic (hF.obj_mem hE)
  obtain ⟨z', hz'⟩ := hF.exists_isBottom hE
  obtain ⟨z, hz⟩ : ∃ z, E.IsBottom z := ⟨_, a.isEP.isBottom_proj hz'⟩
  have hjq (n) : IsEP (j n) (q n) := hL.isEP n
  have hk (i m) (him : i ≤ m) : (system hy).emb him ⨾ (cone a z m).1 = (cone a z i).1 :=
    EPSystem.seqEmb_of_succ (e := fun n => (F.step y n).1) (k := fun n => (cone a z n).1)
      (fun n => (step_cone hy hEl hz n).1) him
  obtain ⟨f, hf, hf'⟩ := hL.existsUnique_desc hEl (fun n => (cone a z n).1) hk
  obtain ⟨g, hfg, hg⟩ := hL.exists_isEP hLl hk (isEP_cone hz) hf
  have hf (n) : j n ⨾ f = (cone a z n).1 := hf n
  have hg (n) : g ⨾ q n = (cone a z n).2 := hg n
  -- the maps compatible with the homeomorphisms are determined on the iterates
  have key {f₁ : Hom L E} {g₁ : Hom E L} {n : ℕ} (h1 : j n ⨾ f₁ = (cone a z n).1)
      (h2 : g₁ ⨾ q n = (cone a z n).2) :
      j (n + 1) ⨾ (h.hom ⨾ F.map f₁ g₁) = F.map (cone a z n).1 (cone a z n).2 := by
    have h3 := F.map_comp (j n) f₁ g₁ (q n)
    rw [h1, h2] at h3
    exact (congrArg (· ⨾ F.map f₁ g₁) (hh n)).trans h3.symm
  have hinv {n : ℕ} : F.map (cone a z n).1 (cone a z n).2 = (cone a z (n + 1)).1 ⨾ a.hom :=
    (cone_succ_hom n).symm
  refine ⟨f, ⟨g, hfg, ?_⟩, ?_⟩
  · have hcomm (n) : j n ⨾ (f ⨾ a.hom) = j n ⨾ (h.hom ⨾ F.map f g) := by
      rw [← Hom.andThen_assoc, hf]
      cases n with
      | zero =>
        have h0 := ((hjq 0).trans h.isEP).trans (F.isEP hfg)
        exact isEP_point_unique hFE.t0Space ((isEP_cone hz 0).trans a.isEP) h0
      | succ n => rw [key (hf n) (hg n), hinv]
    exact hFE.hom_antisymm (hL.le_iff_emb.2 fun n => (hcomm n).le)
      (hL.le_iff_emb.2 fun n => (hcomm n).ge)
  · rintro f₁ ⟨g₁, hfg₁, h₁⟩
    have H (n) : j n ⨾ f₁ = (cone a z n).1 ∧ g₁ ⨾ q n = (cone a z n).2 := by
      induction n with
      | zero => exact ⟨isEP_point_unique hEl.t0Space ((hjq 0).trans hfg₁) (isEP_cone hz 0),
          hom_pointLocale_ext⟩
      | succ n ih =>
        have h1 : j (n + 1) ⨾ f₁ = (cone a z (n + 1)).1 := by
          have h2 : f₁ = (f₁ ⨾ a.hom) ⨾ a.inv := (congrArg (f₁ ⨾ ·) a.hom_inv).symm
          rw [h2, h₁, ← Hom.andThen_assoc, key ih.1 ih.2]
          rfl
        refine ⟨h1, IsEP.proj_unique ((hjq (n + 1)).trans hfg₁)
          (hP.localic (iter_mem hP hF (n + 1))).t0Space ?_⟩
        rw [h1]
        exact isEP_cone hz (n + 1)
    exact hf' f₁ fun n => (H n).1

omit hP hF hLP in
/-- Exercise 15: if `F` maps finite locales to finite locales, then the bilimit is strongly
algebraic and second countable, that is, an SFP domain. -/
theorem isStronglyAlgebraic_of_finite (hLl : L.IsLocalic)
    (hfin : ∀ {D : TopSystem.{u, u}}, D.IsLocalic → Finite D.Ω →
      (F.obj D).IsLocalic ∧ Finite (F.obj D).Ω) : L.IsStronglyAlgebraic ∧ L.IsSecondCountable := by
  have H (n : ℕ) : (F.iter n).IsLocalic ∧ Finite (F.iter n).Ω := by
    induction n with
    | zero => exact ⟨isLocalic_pointLocale, finite_pointLocale⟩
    | succ n ih => exact hfin ih.1 ih.2
  exact (isStronglyAlgebraic_and_isSecondCountable_iff hLl).2 ⟨system hy, j, q, hL, H⟩

end Initial

/-- Exercise 15 as an existence statement. -/
theorem Solvable.exists_solution : ∃ (D : TopSystem.{u, u}) (h : Homeo D (F.obj D)), P D ∧
    ∀ (E : TopSystem.{u, u}) (a : Homeo E (F.obj E)), P E →
      ∃! f : Hom D E, ∃ g, IsEP f g ∧ f ⨾ a.hom = h.hom ⨾ F.map f g :=
  let ⟨_, hy⟩ := hF.exists_isBottom hP.point
  let hL := EPSystem.isBilimit_lim (S := system hy)
  let ⟨h, hh⟩ := exists_homeo_of_isBilimit hy hP hF hL (solution_mem hy hP hF)
  ⟨solution hy, h, solution_mem hy hP hF, fun _ a hE =>
    existsUnique_of_isBilimit hy hP hF hL (solution_mem hy hP hF) hh a hE⟩

end Solution

section Examples

/-- The functor `[D → D]⊥`. -/
def funLift : DomainFunctor.{u} := (arrow ident ident).lifting

theorem solvable_funLift_isScottDomain : funLift.{u}.Solvable IsScottDomain :=
  ⟨fun h => (h.funSpace h).lift, fun _ => ⟨_, isBottom_lift⟩⟩

variable {F : DomainFunctor.{u}}

/-- If `F` preserves the class, then the equation `D ≅ F(D)⊥` can be solved. -/
theorem solvable_lifting
    (hF : ∀ {D}, D.IsStronglyAlgebraic → (F.obj D).IsStronglyAlgebraic) :
    F.lifting.Solvable IsStronglyAlgebraic :=
  ⟨fun h => (hF h).lift, fun _ => ⟨_, isBottom_lift⟩⟩

/-- The functors built from the constructions of this chapter preserve strongly algebraic
locales. -/
inductive IsDomainExpr : DomainFunctor.{u} → Prop
  | ident : IsDomainExpr ident
  | const {A : TopSystem.{u, u}} (hA : A.IsStronglyAlgebraic) : IsDomainExpr (const A)
  | lifting {F : DomainFunctor.{u}} (hF : IsDomainExpr F) : IsDomainExpr F.lifting
  | times {F G : DomainFunctor.{u}} (hF : IsDomainExpr F) (hG : IsDomainExpr G) :
      IsDomainExpr (F.times G)
  | plus {F G : DomainFunctor.{u}} (hF : IsDomainExpr F) (hG : IsDomainExpr G) :
      IsDomainExpr (F.plus G)
  | arrow {F G : DomainFunctor.{u}} (hF : IsDomainExpr F) (hG : IsDomainExpr G) :
      IsDomainExpr (F.arrow G)

theorem IsDomainExpr.isStronglyAlgebraic (hF : IsDomainExpr F) {D : TopSystem.{u, u}}
    (hD : D.IsStronglyAlgebraic) : (F.obj D).IsStronglyAlgebraic := by
  induction hF with
  | ident => exact hD
  | const hA => exact hA
  | lifting _ ih => exact ih.lift
  | times _ _ ih ih' => exact ih.prod ih'
  | plus _ _ ih ih' => exact ih.add ih'
  | arrow _ _ ih ih' => exact ih.funSpace ih'

/-- Section 10.7: every domain equation `D ≅ F(D)⊥`, with `F` built from strongly algebraic
constants by liftings, products, disjoint sums and function spaces, has an initial solution among
the strongly algebraic locales. -/
theorem IsDomainExpr.exists_solution (hF : IsDomainExpr F) :
    ∃ (D : TopSystem.{u, u}) (h : Homeo D (lift (F.obj D))), D.IsStronglyAlgebraic ∧
      ∀ (E : TopSystem.{u, u}) (a : Homeo E (lift (F.obj E))), E.IsStronglyAlgebraic →
        ∃! f : Hom D E, ∃ g, IsEP f g ∧ f ⨾ a.hom = h.hom ⨾ liftMap (F.map f g) :=
  (solvable_lifting hF.isStronglyAlgebraic).exists_solution bilimitClass_isStronglyAlgebraic

/-- Section 10.7: the domain equation `D ≅ [D → D]⊥` has an initial solution, and it is a Scott
domain. -/
theorem exists_solution_funLift : ∃ (D : TopSystem.{u, u}) (h : Homeo D (lift (funSpace D D))),
    D.IsScottDomain ∧ ∀ (E : TopSystem.{u, u}) (a : Homeo E (lift (funSpace E E))),
      E.IsScottDomain → ∃! f : Hom D E, ∃ g, IsEP f g ∧
        f ⨾ a.hom = h.hom ⨾ liftMap (funMap g f) :=
  solvable_funLift_isScottDomain.exists_solution bilimitClass_isScottDomain

section Kahn

variable (X : Type u) [TopologicalSpace X] [DiscreteTopology X]

/-- The functor `(X × D)⊥`. -/
def stream : DomainFunctor.{u} := ((const (ofSpace X)).times ident).lifting

theorem solvable_stream : (stream X).Solvable IsLocalic :=
  ⟨fun h => (IsLocalic.prod (isLocalic_ofSpace_iff.2 isSober_of_t2) h).lift,
    fun _ => ⟨_, isBottom_lift⟩⟩

theorem isBottom_kahn : (kahn X).IsBottom (KSeq.nil : KSeq X) :=
  (kahnEquation X).isEP.isBottom_proj isBottom_lift

/-- The domain equation of the Kahn domain, for the functor `stream X`. -/
noncomputable def streamEquation : Homeo (kahn X) ((stream X).obj (kahn X)) := kahnEquation X

/-- The maps between the iterates and the Kahn domain. -/
noncomputable abbrev streamCone :
    ∀ n, Hom ((stream X).iter n) (kahn X) × Hom (kahn X) ((stream X).iter n) :=
  cone (streamEquation X) KSeq.nil

/-- The maps through the iterates truncate a sequence. -/
theorem streamCone_pt (n : ℕ) (s : KSeq X) :
    ((streamCone X n).2 ⨾ (streamCone X n).1).pt s = KSeq.fin (s.take n) := by
  induction n generalizing s with
  | zero => exact congrArg KSeq.fin (KSeq.take_zero s).symm
  | succ n ih =>
    refine (congrFun (congrArg Hom.pt
      (cone_idem_succ (a := streamEquation X) (z := KSeq.nil) n)) s).trans ?_
    rcases s.eq_nil_or_cons with rfl | ⟨b, s, rfl⟩
    · exact congrArg KSeq.fin (KSeq.take_nil (n + 1)).symm
    · rw [KSeq.take_succ_cons]
      refine Eq.trans ?_ (congrArg (KSeq.cons b) (ih s))
      change KSeq.ofOption (Option.map _ (KSeq.uncons (KSeq.cons b s))) = _
      rw [KSeq.uncons_cons]
      rfl

/-- The Kahn domain is the bilimit solution of its domain equation. -/
theorem isBilimit_kahn : IsBilimit (system (F := stream X) isBottom_lift)
    (fun n => (streamCone X n).1) (fun n => (streamCone X n).2) := by
  refine isBilimit_cone _ isLocalic_kahn (isBottom_kahn X) (isSpatial_kahn.isHomJoin fun s a => ?_)
  constructor
  · rintro ⟨l, hl, hs⟩
    refine ⟨l.list.length, ?_⟩
    have h : ((streamCone X l.list.length).2 ⨾ (streamCone X l.list.length).1).pt s =
        KSeq.fin l.list := (streamCone_pt X _ s).trans (congrArg KSeq.fin hs)
    exact (iff_of_eq (congrArg (fun s => (kahn X).sat s a) h)).2 (kahn_sat_fin.2 hl)
  · rintro ⟨n, hn⟩
    exact Hom.spec_of_le (isEP_cone (isBottom_kahn X) n).proj_emb s a hn

/-- The Kahn domain is the initial solution of `D ≅ (X × D)⊥`. -/
theorem existsUnique_kahn {E : TopSystem.{u, u}} (a : Homeo E (streamFunctor X E))
    (hE : E.IsLocalic) : ∃! f : Hom (kahn X) E, ∃ g, IsEP f g ∧
      f ⨾ a.hom = (kahnEquation X).hom ⨾ (stream X).map f g :=
  existsUnique_of_isBilimit (F := stream X) isBottom_lift bilimitClass_isLocalic
    (solvable_stream X) (isBilimit_kahn X) isLocalic_kahn (h := streamEquation X)
    cone_succ_hom a hE

end Kahn

end Examples

end DomainFunctor

end TopologyViaLogic
