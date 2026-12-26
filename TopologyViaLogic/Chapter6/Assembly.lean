module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas
public import TopologyViaLogic.Chapter5.Locale
public import TopologyViaLogic.Chapter6.OpenClosed

/-!
# Chapter 6, Exercises 1 and 2: the frame of sublocales

By Corollary 6.2.5 and Theorem 6.2.9, the sublocales of the locale of a frame `A` are described by
the frame `Nucleus A`. This is the frame `A'` of the exercises: it arises from `A` by freely
adjoining a complement to every element. The element `a` of `A` is interpreted as the nucleus of
the closed sublocale `c(a)`, and `aᶜ` as that of the open sublocale `o(a)`.

`isPresentedBy_assemblyRel_cIdeal` gives the same presentation for the frame of `C`-ideals, with
which Corollary 6.2.5 is formulated. The remark in small print about regular epimorphisms is not
formalized.
-/

@[expose] public section

open Order TopologicalSpace

universe u v

namespace TopologyViaLogic

variable {A : Type u} [Frame A] {B : Type v} [Frame B]

variable (A) in
/-- Exercise 2. The homomorphism `i : A → A'`. -/
def assemblyHom : FrameHom A (Nucleus A) where
  toFun := closedNucleus
  map_inf' a b := Nucleus.ext fun x => sup_inf_right a b x
  map_top' := Nucleus.ext fun x => top_sup_eq x
  map_sSup' S := by
    refine le_antisymm (fun x => sup_le (sSup_le fun a ha => ?_) Nucleus.le_apply)
      (sSup_le ?_)
    · exact (le_sup_left : a ≤ a ⊔ x).trans
        ((le_sSup (Set.mem_image_of_mem _ ha) : closedNucleus a ≤ _) x)
    · rintro _ ⟨a, ha, rfl⟩ x
      exact sup_le_sup_right (le_sSup ha) x

theorem assemblyHom_apply (a : A) : assemblyHom A a = closedNucleus a := rfl

/-- Exercise 2 (i). Every `i(a)` has a complement. -/
theorem isCompl_assemblyHom (a : A) : IsCompl (assemblyHom A a) (openNucleus a) :=
  isCompl_closedNucleus_openNucleus

/-- Every nucleus is a join of nuclei `c(a) ⊓ o(b)`. -/
theorem nucleus_eq_iSup (n : Nucleus A) :
    n = ⨆ a, closedNucleus (n a) ⊓ openNucleus a := by
  refine le_antisymm (fun a => ?_) (iSup_le fun a x => ?_)
  · refine le_trans ?_ ((le_iSup (fun a => closedNucleus (n a) ⊓ openNucleus a) a) a)
    exact le_inf le_sup_left ((le_himp_iff.2 inf_le_right : n a ≤ a ⇨ a))
  · change (n a ⊔ x) ⊓ (a ⇨ x) ≤ n x
    have h : n a ⊓ (a ⇨ x) ≤ n x := by
      refine (inf_le_inf_left _ (Nucleus.le_apply (n := n))).trans ?_
      rw [← Nucleus.map_inf]
      exact n.monotone (inf_himp_self a x ▸ inf_le_right)
    rw [inf_sup_right]
    exact sup_le h (inf_le_left.trans Nucleus.le_apply)

section Lift

variable (j : FrameHom A B)

/-- The right adjoint of `assemblyLift`. -/
def assemblyAdjoint (b : B) : Nucleus A := kerNucleus ((closedNucleus b).restrict.comp j)

theorem le_assemblyAdjoint_iff {b : B} {a a' : A} :
    a ≤ assemblyAdjoint j b a' ↔ j a ≤ j a' ⊔ b := by
  refine le_kerNucleus_iff.trans ?_
  exact ((closedNucleus b).giRestrict.gc _ _).trans le_closedNucleus_iff

variable {j} (hj : ∀ a, IsComplemented (j a))

theorem isCompl_compl_of_isComplemented {b : B} (h : IsComplemented b) : IsCompl b bᶜ := by
  obtain ⟨c, hc⟩ := h
  rwa [hc.compl_eq]

include hj in
theorem iSup_le_iff_le_assemblyAdjoint {n : Nucleus A} {b : B} :
    ⨆ a, j (n a) ⊓ (j a)ᶜ ≤ b ↔ n ≤ assemblyAdjoint j b := by
  rw [iSup_le_iff]
  refine forall_congr' fun a => Iff.trans ?_ (le_assemblyAdjoint_iff j).symm
  have h := isCompl_compl_of_isComplemented (hj a)
  constructor
  · intro hb
    calc j (n a) = j (n a) ⊓ (j a ⊔ (j a)ᶜ) := by rw [h.sup_eq_top, inf_top_eq]
      _ ≤ j a ⊔ b := by rw [inf_sup_left]; exact sup_le_sup inf_le_right hb
  · intro hb
    refine (inf_le_inf_right _ hb).trans ?_
    rw [inf_sup_right, h.inf_eq_bot, bot_sup_eq]
    exact inf_le_left

/-- Exercise 2 (ii). The homomorphism out of `A'` given by a homomorphism `j` whose values have
complements. -/
def assemblyLift : FrameHom (Nucleus A) B where
  toFun n := ⨆ a, j (n a) ⊓ (j a)ᶜ
  map_top' := top_le_iff.1 (le_iSup_of_le ⊥ (by simp))
  map_inf' n m := by
    refine le_antisymm (le_inf (iSup_mono fun a => ?_) (iSup_mono fun a => ?_)) ?_
    · exact inf_le_inf_right _ (OrderHomClass.mono j inf_le_left)
    · exact inf_le_inf_right _ (OrderHomClass.mono j inf_le_right)
    · rw [iSup_inf_iSup]
      refine iSup_le fun ⟨a, b⟩ => le_iSup_of_le (a ⊔ b) ?_
      have h : j (a ⊔ b) = j a ⊔ j b := map_sup j a b
      rw [h, compl_sup, inf_inf_inf_comm, ← map_inf j]
      exact inf_le_inf_right _ (OrderHomClass.mono j
        (inf_le_inf (n.monotone le_sup_left) (m.monotone le_sup_right)))
  map_sSup' N := eq_of_forall_ge_iff fun b => by
    rw [iSup_le_iff_le_assemblyAdjoint hj, sSup_le_iff, sSup_le_iff, Set.forall_mem_image]
    exact forall₂_congr fun n _ => (iSup_le_iff_le_assemblyAdjoint hj).symm

theorem assemblyLift_closedNucleus (a : A) : assemblyLift hj (closedNucleus a) = j a := by
  refine le_antisymm (iSup_le fun b => ?_) (le_iSup_of_le ⊥ ?_)
  · rw [closedNucleus_apply, map_sup, inf_sup_right, inf_compl_self, sup_bot_eq]
    exact inf_le_left
  · rw [closedNucleus_apply, sup_bot_eq, map_bot, compl_bot, inf_top_eq]

end Lift

/-- Exercise 2. The homomorphism `i` is an epimorphism of frames. -/
theorem assembly_hom_ext {f g : FrameHom (Nucleus A) B}
    (h : f.comp (assemblyHom A) = g.comp (assemblyHom A)) : f = g := by
  have h1 (a : A) : f (closedNucleus a) = g (closedNucleus a) := DFunLike.congr_fun h a
  have h2 (a : A) : f (openNucleus a) = g (openNucleus a) := by
    have hf := (isCompl_assemblyHom a).map f
    have hg := (isCompl_assemblyHom a).map g
    exact hf.right_unique ((h1 a : f (assemblyHom A a) = _) ▸ hg)
  refine FrameHom.ext fun n => ?_
  rw [nucleus_eq_iSup n, map_iSup, map_iSup]
  exact iSup_congr fun a => by rw [map_inf, map_inf, h1, h2]

/-- Exercise 2 (ii). The universal property of `i : A → A'`. -/
theorem existsUnique_assemblyLift (j : FrameHom A B) (hj : ∀ a, IsComplemented (j a)) :
    ∃! f : FrameHom (Nucleus A) B, f.comp (assemblyHom A) = j :=
  have h : (assemblyLift hj).comp (assemblyHom A) = j :=
    FrameHom.ext (assemblyLift_closedNucleus hj)
  ⟨_, h, fun _ hf => assembly_hom_ext (hf.trans h.symm)⟩

/-- Exercise 2. The homomorphism `i` is one-to-one. -/
theorem assemblyHom_injective : Function.Injective (assemblyHom A) := fun a b h => by
  simpa [assemblyHom_apply, closedNucleus_apply] using DFunLike.congr_fun h ⊥

/-- Exercise 2. The homomorphism `i` is onto only if all elements of `A` have complements. -/
theorem assemblyHom_surjective_iff :
    Function.Surjective (assemblyHom A) ↔ ∀ a : A, IsComplemented a := by
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h (openNucleus a)
    have hc := isCompl_assemblyHom a
    rw [← hb, isCompl_iff, disjoint_iff, codisjoint_iff, ← map_inf, ← map_sup] at hc
    refine ⟨b, isCompl_iff.2 ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩⟩
    · exact assemblyHom_injective (hc.1.trans (map_bot _).symm)
    · exact assemblyHom_injective (hc.2.trans (map_top _).symm)
  · intro h n
    let f := assemblyLift (j := FrameHom.id A) h
    refine ⟨f n, ?_⟩
    have : (assemblyHom A).comp f = .id _ := assembly_hom_ext <| FrameHom.ext fun a =>
      congrArg (assemblyHom A) (assemblyLift_closedNucleus h a)
    exact DFunLike.congr_fun this n

/-- Exercise 2. In general `i` is not onto, for example for the open sets of the real line. -/
theorem not_surjective_assemblyHom_real : ¬ Function.Surjective (assemblyHom (Opens ℝ)) := by
  intro h
  obtain ⟨V, hV⟩ := assemblyHom_surjective_iff.1 h ⟨Set.Ioi 0, isOpen_Ioi⟩
  have hc : IsClopen (Set.Ioi (0 : ℝ)) := by
    refine ⟨isOpen_compl_iff.1 ?_, isOpen_Ioi⟩
    have : IsCompl (Set.Ioi (0 : ℝ)) (V : Set ℝ) := by
      refine isCompl_iff.2 ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
      · exact congrArg (fun U : Opens ℝ => (U : Set ℝ)) hV.inf_eq_bot
      · exact congrArg (fun U : Opens ℝ => (U : Set ℝ)) hV.sup_eq_top
    rw [this.compl_eq]
    exact V.isOpen
  rcases isClopen_iff.1 hc with h | h
  · exact Set.eq_empty_iff_forall_notMem.1 h 1 one_pos
  · exact lt_irrefl (0 : ℝ) (Set.eq_univ_iff_forall.1 h 0)

section Presentation

variable (A) in
/-- Exercise 1. The equations that present `A'`. The generator `inl a` is `a`, and `inr b` is
`bᶜ`. The relations holding in `A` are represented by those of `CanonicalRel`. -/
inductive AssemblyRel : FreeFrame (A ⊕ A) → FreeFrame (A ⊕ A) → Prop
  | rel (x y : FreeFrame A) (h : CanonicalRel A x y) :
      AssemblyRel (FreeFrame.lift (fun a => .of (.inl a)) x)
        (FreeFrame.lift (fun a => .of (.inl a)) y)
  | sup (a : A) : AssemblyRel (.of (.inl a) ⊔ .of (.inr a)) ⊤
  | inf (a : A) : AssemblyRel (.of (.inl a) ⊓ .of (.inr a)) ⊥

theorem validates_assemblyRel_iff {φ : A ⊕ A → B} :
    Validates (SymmRel (AssemblyRel A)) φ ↔
      (∃ f : FrameHom A B, ∀ a, f a = φ (.inl a)) ∧ ∀ a, IsCompl (φ (.inl a)) (φ (.inr a)) := by
  have key (x : FreeFrame A) : FreeFrame.lift φ (FreeFrame.lift (fun a => .of (.inl a)) x) =
      FreeFrame.lift (fun a => φ (.inl a)) x := by
    rw [← FreeFrame.lift_comp]
    exact congrArg (FreeFrame.lift · x) (funext fun a => FreeFrame.lift_of φ _)
  rw [validates_symmRel_iff]
  constructor
  · intro h
    have hc : Validates (SymmRel (CanonicalRel A)) fun a => φ (.inl a) :=
      validates_symmRel_iff.2 fun x y hxy => by
        rw [← key, ← key]
        exact h _ _ (.rel x y hxy)
    obtain ⟨f, hf, -⟩ := (isPresentedBy_canonicalRel A).existsUnique_lift _ hc
    refine ⟨⟨f, hf⟩, fun a => isCompl_iff.2 ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩⟩
    · simpa using h _ _ (.inf a)
    · simpa using h _ _ (.sup a)
  · rintro ⟨⟨f, hf⟩, hc⟩ _ _ (⟨x, y, h⟩ | a | a)
    · have hf' : f ∘ (id : A → A) = fun a => φ (.inl a) := funext hf
      rw [key, key, ← hf', FreeFrame.lift_comp, FreeFrame.lift_comp]
      exact congrArg f (validates_symmRel_iff.1 (isPresentedBy_canonicalRel A).1 x y h)
    · simpa using (hc a).sup_eq_top
    · simpa using (hc a).inf_eq_bot

variable (A) in
/-- Exercise 1. The interpretation of the generators in `A'`. -/
def assemblyGen : A ⊕ A → Nucleus A := Sum.elim closedNucleus openNucleus

/-- Exercise 1 (Joyal and Tierney). The presentation of the frame `A'` of nuclei. -/
theorem isPresentedBy_assemblyRel :
    IsPresentedBy (SymmRel (AssemblyRel A)) (assemblyGen A) := by
  have hv : Validates (SymmRel (AssemblyRel A)) (assemblyGen A) :=
    validates_assemblyRel_iff.2 ⟨⟨assemblyHom A, fun _ => rfl⟩, isCompl_assemblyHom⟩
  obtain ⟨⟨f, hf⟩, hc⟩ := validates_assemblyRel_iff.1
    (Fr.validates_of (R := SymmRel (AssemblyRel A)))
  have hj (a) : IsComplemented (f a) := ⟨_, (hf a).symm ▸ hc a⟩
  have h1 (a) : assemblyLift hj (closedNucleus a) = Fr.of _ (.inl a) :=
    (assemblyLift_closedNucleus hj a).trans (hf a)
  refine .of_inverse hv (assemblyLift hj) ?_ fun n => ?_
  · rintro (a | a)
    · exact h1 a
    · exact ((isCompl_assemblyHom a).map (assemblyLift hj)).right_unique ((h1 a).symm ▸ hc a)
  · have : (Fr.lift _ hv).comp (assemblyLift hj) = .id _ := assembly_hom_ext <|
      FrameHom.ext fun a => (congrArg _ (h1 a)).trans (Fr.lift_of _ hv (.inl a))
    exact DFunLike.congr_fun this n

/-- Exercise 1, for the frame of `C`-ideals of Corollary 6.2.5. -/
theorem isPresentedBy_assemblyRel_cIdeal :
    IsPresentedBy (SymmRel (AssemblyRel A)) ((cIdealIso A).symm ∘ assemblyGen A) :=
  isPresentedBy_assemblyRel.comp_bijective (frameHomOfOrderIso (cIdealIso A).symm)
    (cIdealIso A).symm.bijective

/-- Exercise 1. The locale of `A'` has the same points as that of `A`. -/
theorem bijective_points_assembly :
    Function.Bijective fun x : FrameHom (Nucleus A) Prop => x.comp (assemblyHom A) :=
  ⟨fun _ _ => assembly_hom_ext, fun x =>
    (existsUnique_assemblyLift x fun a => exists_isCompl (x a)).exists⟩

end Presentation

end TopologyViaLogic
