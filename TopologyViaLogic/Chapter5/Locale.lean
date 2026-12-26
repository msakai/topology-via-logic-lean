module

public import Mathlib.Order.Irreducible
public import TopologyViaLogic.Chapter5.System

/-!
# Section 5.4: locales, localification, and descriptions of points

Example 5.4.4 (the Kahn domain) is in `TopologyViaLogic.Chapter5.Kahn`.
-/

@[expose] public section

open Order

universe u v u₁ v₁

namespace TopologyViaLogic

/-- An order isomorphism of frames, as a frame homomorphism. -/
def frameHomOfOrderIso {A : Type v} {B : Type v₁} [Frame A] [Frame B] (e : A ≃o B) :
    FrameHom A B where
  toFun := e
  map_inf' := e.map_inf
  map_top' := e.map_top
  map_sSup' S := by rw [e.map_sSup, sSup_image]

/-- Two frame homomorphisms inverse to each other give an order isomorphism. -/
def orderIsoOfInverse {A : Type v} {B : Type v₁} [Frame A] [Frame B] (f : FrameHom A B)
    (g : FrameHom B A) (h1 : g.comp f = .id A) (h2 : f.comp g = .id B) : A ≃o B where
  toFun := f
  invFun := g
  left_inv := DFunLike.congr_fun h1
  right_inv := DFunLike.congr_fun h2
  map_rel_iff' {a b} := ⟨fun h => by
    have := OrderHomClass.mono g h
    exact (DFunLike.congr_fun h1 a).symm.trans_le (this.trans_eq (DFunLike.congr_fun h1 b)),
    fun h => OrderHomClass.mono f h⟩

namespace TopSystem

/-- Definition 5.4.1. The locale corresponding to a frame, as a topological system whose
points are the frame homomorphisms to `Prop`. -/
def ofFrame (A : Type v) [Frame A] : TopSystem.{v, v} := ⟨FrameHom A Prop, A, _root_.id⟩

variable {D : TopSystem.{u, v}} {A : Type v₁} [Frame A]

/-- A map into a locale is determined by its opens part. -/
theorem hom_ofFrame_ext {f g : Hom D (ofFrame A)} (h : f.Ω = g.Ω) : f = g := by
  refine Hom.ext (funext fun x => FrameHom.ext fun b => propext ?_) h
  exact (f.sat_iff x b).symm.trans ((by rw [h]) : _ ↔ _) |>.trans (g.sat_iff x b)

/-- Maps from a system to a locale correspond to frame homomorphisms. -/
def homFrameEquiv (D : TopSystem.{u, v}) (A : Type v₁) [Frame A] :
    Hom D (ofFrame A) ≃ FrameHom A D.Ω where
  toFun f := f.Ω
  invFun φ := ⟨fun x => (D.sat x).comp φ, φ, fun _ _ => Iff.rfl⟩
  left_inv _ := hom_ofFrame_ext rfl
  right_inv _ := rfl

/-- Proposition 5.4.2. Maps between locales are frame homomorphisms in reverse. -/
def homLocaleEquiv (A : Type v) (B : Type v₁) [Frame A] [Frame B] :
    Hom (ofFrame A) (ofFrame B) ≃ FrameHom B A :=
  homFrameEquiv (ofFrame A) B

/-- Theorem 5.4.3 (i). The localification of a system. -/
def loc (D : TopSystem.{u, v}) : TopSystem.{v, v} := ofFrame D.Ω

/-- Theorem 5.4.3 (ii). The localification map `p : D → Loc D`. -/
def locMap (D : TopSystem.{u, v}) : Hom D D.loc := ⟨D.sat, FrameHom.id _, fun _ _ => Iff.rfl⟩

/-- Theorem 5.4.3 (iii). Maps from `D` to a locale factor uniquely through `Loc D`. -/
theorem existsUnique_loc_factor (f : Hom D (ofFrame A)) :
    ∃! g : Hom D.loc (ofFrame A), D.locMap ⨾ g = f := by
  refine ⟨(homFrameEquiv D.loc A).symm f.Ω, hom_ofFrame_ext rfl, ?_⟩
  rintro g rfl
  exact hom_ofFrame_ext rfl

/-- A system is localic if it is homeomorphic to a locale. -/
def IsLocalic (D : TopSystem.{u, v}) : Prop :=
  ∃ (A : Type v) (_ : Frame A), Nonempty (Homeo D (ofFrame A))

theorem isLocalic_ofFrame (A : Type v) [Frame A] : (ofFrame A).IsLocalic :=
  ⟨A, _, ⟨Homeo.refl _⟩⟩

theorem isLocalic_loc (D : TopSystem.{u, v}) : D.loc.IsLocalic := isLocalic_ofFrame _

/-- A system is localic iff every abstract point comes from a unique concrete one. -/
theorem isLocalic_iff_bijective : D.IsLocalic ↔ Function.Bijective D.sat := by
  constructor
  · rintro ⟨A, _, ⟨h⟩⟩
    constructor
    · intro x y hxy
      rw [← h.inv_pt_hom_pt x, ← h.inv_pt_hom_pt y]
      congr 1
      refine FrameHom.ext fun b => propext ?_
      exact (h.hom.sat_iff x b).symm.trans ((by rw [hxy]) : _ ↔ _) |>.trans (h.hom.sat_iff y b)
    · intro φ
      refine ⟨h.inv.pt (φ.comp h.hom.Ω), FrameHom.ext fun a => propext ?_⟩
      refine (h.inv.sat_iff _ a).symm.trans ?_
      change φ (h.hom.Ω (h.inv.Ω a)) ↔ φ a
      rw [h.hom_Ω_inv_Ω]
  · exact fun h => ⟨D.Ω, _, ⟨Homeo.ofBijective D.locMap h Function.bijective_id⟩⟩

/-- Isomorphic frames give homeomorphic locales. -/
def homeoOfOrderIso {A : Type u} {B : Type v₁} [Frame A] [Frame B] (e : A ≃o B) :
    Homeo (ofFrame A) (ofFrame B) where
  hom := (homLocaleEquiv A B).symm (frameHomOfOrderIso e.symm)
  inv := (homLocaleEquiv B A).symm (frameHomOfOrderIso e)
  hom_inv := hom_ofFrame_ext (by ext a; exact e.symm_apply_apply a)
  inv_hom := hom_ofFrame_ext (by ext a; exact e.apply_symm_apply a)

/-- A localic system is homeomorphic to the locale of its frame. -/
noncomputable def IsLocalic.homeoLoc (hD : D.IsLocalic) : Homeo D (ofFrame D.Ω) :=
  .ofBijective (D.locMap) (isLocalic_iff_bijective.1 hD) Function.bijective_id

/-- A continuous map into a localic system is determined by its action on the opens. -/
theorem IsLocalic.hom_ext {E : TopSystem.{u₁, v₁}} (hE : E.IsLocalic)
    {f g : Hom D E} (h : ∀ b, f.Ω b = g.Ω b) : f = g :=
  Hom.ext (funext fun x => (isLocalic_iff_bijective.1 hE).1 (DFunLike.ext _ _ fun b => propext <|
    (f.sat_iff x b).symm.trans ((by rw [h b]) : _ ↔ _) |>.trans (g.sat_iff x b)))
    (FrameHom.ext h)

/-- A frame homomorphism gives a continuous map into a localic system. -/
noncomputable def IsLocalic.homOf {E : TopSystem.{u₁, v₁}} (hE : E.IsLocalic)
    (φ : FrameHom E.Ω D.Ω) : Hom D E :=
  (homFrameEquiv D E.Ω).symm φ ⨾ hE.homeoLoc.inv

theorem IsLocalic.homOf_Ω {E : TopSystem.{u₁, v₁}} (hE : E.IsLocalic)
    (φ : FrameHom E.Ω D.Ω) (b : E.Ω) :
    (hE.homOf φ).Ω b = φ b := congrArg φ (hE.homeoLoc.hom_Ω_inv_Ω b)

end TopSystem

section Points

variable {A : Type v} [Frame A]

/-- Definition 5.4.5 (i). An upper set closed under finite meets. It may be improper. -/
structure IsFilter (F : Set A) : Prop where
  upper : IsUpperSet F
  finsetInf_mem : ∀ S : Finset A, (∀ a ∈ S, a ∈ F) → S.inf id ∈ F

theorem IsFilter.top_mem {F : Set A} (h : IsFilter F) : ⊤ ∈ F := by
  simpa using h.finsetInf_mem ∅

theorem IsFilter.inf_mem {F : Set A} (h : IsFilter F) {a b : A} (ha : a ∈ F) (hb : b ∈ F) :
    a ⊓ b ∈ F := by
  classical simpa using h.finsetInf_mem {a, b} (by simp [ha, hb])

theorem IsFilter.of_inf {F : Set A} (up : IsUpperSet F) (top : ⊤ ∈ F)
    (inf : ∀ a ∈ F, ∀ b ∈ F, a ⊓ b ∈ F) : IsFilter F :=
  ⟨up, fun _ hS => Finset.inf_induction (p := (· ∈ F)) top inf hS⟩

/-- Definition 5.4.5 (ii). -/
structure IsPrimeFilter (F : Set A) : Prop extends IsFilter F where
  exists_mem_of_finsetSup : ∀ S : Finset A, S.sup id ∈ F → ∃ a ∈ S, a ∈ F

/-- Definition 5.4.5 (iii). -/
structure IsCompletelyPrimeFilter (F : Set A) : Prop extends IsFilter F where
  exists_mem_of_sSup : ∀ S : Set A, sSup S ∈ F → ∃ a ∈ S, a ∈ F

theorem IsCompletelyPrimeFilter.isPrimeFilter {F : Set A} (h : IsCompletelyPrimeFilter F) :
    IsPrimeFilter F :=
  ⟨h.toIsFilter, fun S hS => h.exists_mem_of_sSup S (by rwa [Finset.sup_id_eq_sSup] at hS)⟩

/-- Definition 5.4.5 (iv). -/
def IsPrimeElem (p : A) : Prop := ∀ S : Finset A, S.inf id ≤ p → ∃ a ∈ S, a ≤ p

/-- Primality only has to be checked on empty and binary meets. -/
theorem isPrimeElem_iff {p : A} :
    IsPrimeElem p ↔ p ≠ ⊤ ∧ ∀ a b, a ⊓ b ≤ p → a ≤ p ∨ b ≤ p := by
  classical
  constructor
  · intro h
    refine ⟨?_, fun a b hab => by simpa using h {a, b} (by simpa using hab)⟩
    rintro rfl
    simpa using h ∅ le_top
  · rintro ⟨htop, h⟩ S
    induction S using Finset.induction_on with
    | empty => exact fun hS => absurd (top_le_iff.1 (by simpa using hS)) htop
    | insert a S _ ih =>
      intro hS
      rw [Finset.inf_insert] at hS
      rcases h _ _ hS with ha | hS
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨b, hb, hbp⟩ := ih hS
        exact ⟨b, by simp [hb], hbp⟩

/-- The book's prime elements are Mathlib's `InfPrime` elements. -/
theorem isPrimeElem_iff_infPrime {p : A} : IsPrimeElem p ↔ InfPrime p := by
  rw [isPrimeElem_iff, InfPrime, isMax_iff_eq_top]

/-- The point whose true-kernel is a given completely prime filter. -/
def pointOfFilter (F : Set A) (h : IsCompletelyPrimeFilter F) : FrameHom A Prop where
  toFun a := a ∈ F
  map_inf' _ _ := propext
    ⟨fun hab => ⟨h.upper inf_le_left hab, h.upper inf_le_right hab⟩,
      fun hab => h.inf_mem hab.1 hab.2⟩
  map_top' := eq_true h.top_mem
  map_sSup' S := propext <| by
    simp only [sSup_image, iSup_Prop_eq, exists_prop]
    exact ⟨h.exists_mem_of_sSup S, fun ⟨a, ha, haF⟩ => h.upper (le_sSup ha) haF⟩

/-- The point whose false-kernel is the down-set of a given prime element. -/
def pointOfPrime (p : A) (h : IsPrimeElem p) : FrameHom A Prop where
  toFun a := ¬ a ≤ p
  map_inf' a b := propext
    ⟨fun hab => ⟨fun ha => hab (inf_le_left.trans ha), fun hb => hab (inf_le_right.trans hb)⟩,
      fun hab hle => ((isPrimeElem_iff.1 h).2 a b hle).elim hab.1 hab.2⟩
  map_top' := eq_true fun htop => (isPrimeElem_iff.1 h).1 (top_le_iff.1 htop)
  map_sSup' S := by
    simp only [sSup_le_iff, not_forall, sSup_image, iSup_Prop_eq, exists_prop]

@[simp] theorem pointOfPrime_apply {p : A} (h : IsPrimeElem p) (a : A) :
    pointOfPrime p h a ↔ ¬ a ≤ p := Iff.rfl

theorem isCompletelyPrimeFilter_trueKernel (x : FrameHom A Prop) :
    IsCompletelyPrimeFilter {a | x a} where
  upper _ _ hab ha := OrderHomClass.mono x hab ha
  finsetInf_mem S := (TopSystem.sat_finsetInf (D := TopSystem.ofFrame A) (x := x) S).2
  exists_mem_of_sSup S := (TopSystem.sat_sSup (D := TopSystem.ofFrame A) (x := x) S).1

/-- The largest open not satisfied by a point. -/
def primeOfPoint (x : FrameHom A Prop) : A := sSup {a | ¬ x a}

theorem le_primeOfPoint_iff (x : FrameHom A Prop) (a : A) : a ≤ primeOfPoint x ↔ ¬ x a := by
  refine ⟨fun h ha => ?_, fun h => le_sSup h⟩
  obtain ⟨b, hb, hxb⟩ := (TopSystem.sat_sSup (D := TopSystem.ofFrame A) (x := x) _).1
    (OrderHomClass.mono x h ha)
  exact hb hxb

theorem isPrimeElem_primeOfPoint (x : FrameHom A Prop) : IsPrimeElem (primeOfPoint x) := by
  intro S hS
  rw [le_primeOfPoint_iff] at hS
  by_contra! h
  refine hS ((TopSystem.sat_finsetInf (D := TopSystem.ofFrame A) (x := x) S).2 fun a ha => ?_)
  exact not_not.1 fun hx => h a ha ((le_primeOfPoint_iff x a).2 hx)

/-- Lemma 5.4.6 (i). -/
theorem exists_trueKernel_eq_iff {F : Set A} :
    (∃ x : FrameHom A Prop, {a | x a} = F) ↔ IsCompletelyPrimeFilter F :=
  ⟨by rintro ⟨x, rfl⟩; exact isCompletelyPrimeFilter_trueKernel x,
    fun h => ⟨pointOfFilter F h, rfl⟩⟩

/-- Lemma 5.4.6 (ii). -/
theorem exists_falseKernel_eq_iff {I : Set A} :
    (∃ x : FrameHom A Prop, {a | ¬ x a} = I) ↔ ∃ p, IsPrimeElem p ∧ I = Set.Iic p := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, isPrimeElem_primeOfPoint x, Set.ext fun a => (le_primeOfPoint_iff x a).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨pointOfPrime p hp, Set.ext fun a => not_not⟩

/-- Proposition 5.4.7, (i) and (ii). -/
def pointEquivFilter : FrameHom A Prop ≃ {F : Set A // IsCompletelyPrimeFilter F} where
  toFun x := ⟨_, isCompletelyPrimeFilter_trueKernel x⟩
  invFun F := pointOfFilter F.1 F.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Proposition 5.4.7, (i) and (iii). -/
def pointEquivPrime : FrameHom A Prop ≃ {p : A // IsPrimeElem p} where
  toFun x := ⟨_, isPrimeElem_primeOfPoint x⟩
  invFun p := pointOfPrime p.1 p.2
  left_inv x := FrameHom.ext fun a => propext <| by
    rw [pointOfPrime_apply, le_primeOfPoint_iff, not_not]
  right_inv p := Subtype.ext <| eq_of_forall_le_iff fun a => by
    rw [le_primeOfPoint_iff, pointOfPrime_apply, not_not]

end Points

end TopologyViaLogic
