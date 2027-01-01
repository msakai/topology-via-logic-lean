module

public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.Constructions
public import TopologyViaLogic.Chapter6.Subsystem

/-!
# Section 6.3: topological sums

Sums are indexed by an arbitrary type, and Proposition 6.3.4 is proved for arbitrary families:
decompositions `D ≅ ∑ i, E i` correspond to partitions of `⊤ : ΩD`. The complementary pairs of
the book are the case of the index type `Bool` (`isPartition_cond_iff`).

Proposition 6.3.3 (iii) needs no separate statement: spaces and locales are systems here, so
Theorem 6.3.2 applies to them directly.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ w

namespace TopologyViaLogic

section Frames

variable {ι : Type w} {A : ι → Type v} [∀ i, Frame (A i)] {B : Type v₁} [Frame B]

/-- A projection from a product of frames. -/
def evalHom (A : ι → Type v) [∀ i, Frame (A i)] (i : ι) : FrameHom (∀ i, A i) (A i) where
  toFun a := a i
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by rw [sSup_apply, sSup_image, iSup_subtype']

/-- The frame homomorphism into a product given by its components. -/
def piHom (f : ∀ i, FrameHom B (A i)) : FrameHom B (∀ i, A i) where
  toFun c i := f i c
  map_inf' _ _ := funext fun i => map_inf (f i) _ _
  map_top' := funext fun i => map_top (f i)
  map_sSup' S := funext fun i => by
    rw [map_sSup (f i), sSup_image, sSup_image, iSup_apply]
    simp only [iSup_apply]

open Classical in
/-- The function `j_μ : A_μ → ∏ A_λ` of the proof of Proposition 6.3.3. -/
noncomputable def single (i : ι) (a : A i) : ∀ i, A i := Function.update (fun _ => ⊥) i a

@[simp] theorem single_same (i : ι) (a : A i) : single i a i = a := by
  simp [single]

theorem single_ne {i j : ι} (h : j ≠ i) (a : A i) : single i a j = ⊥ := by
  simp [single, h]

theorem single_bot (i : ι) : single i (⊥ : A i) = ⊥ := by
  funext j
  by_cases h : j = i
  · subst h; exact single_same j ⊥
  · exact single_ne h ⊥

theorem le_single_iff {i : ι} {a : A i} {c : ∀ i, A i} :
    c ≤ single i a ↔ c i ≤ a ∧ ∀ j, j ≠ i → c j = ⊥ := by
  constructor
  · exact fun h => ⟨(h i).trans (single_same i a).le,
      fun j hj => le_bot_iff.1 ((h j).trans (single_ne hj a).le)⟩
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; exact h1.trans (single_same j a).ge
    · exact (h2 j hj).le.trans bot_le

theorem inf_single_top (i : ι) (c : ∀ i, A i) : c ⊓ single i ⊤ = single i (c i) := by
  funext j
  rw [Pi.inf_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [single_ne hj]

theorem iSup_single_top : ⨆ i, single i (⊤ : A i) = ⊤ :=
  top_le_iff.1 fun i => (single_same i ⊤).ge.trans (le_iSup (fun i => single i (⊤ : A i)) i i)

/-- A point of a product of frames is given by a point of one of the factors. -/
theorem exists_comp_evalHom_eq (z : FrameHom (∀ i, A i) Prop) :
    ∃ (i : ι) (x : FrameHom (A i) Prop), x.comp (evalHom A i) = z := by
  have hz : z (⨆ i, single i (⊤ : A i)) := by rw [iSup_single_top, map_top]; trivial
  rw [map_iSup, iSup_Prop_eq] at hz
  obtain ⟨i, hi⟩ := hz
  have key (c : ∀ i, A i) : z (single i (c i)) = z c := by
    rw [← inf_single_top, map_inf]
    exact propext ⟨fun hc => hc.1, fun hc => ⟨hc, hi⟩⟩
  have key' {c : ∀ i, A i} {a : A i} (h : c i = a) : z (single i a) = z c := h ▸ key c
  refine ⟨i, ⟨⟨⟨fun a => z (single i a), fun a b => ?_⟩, eq_true hi⟩, fun S => ?_⟩,
    FrameHom.ext key⟩
  · rw [← map_inf]
    exact key' (by rw [Pi.inf_apply, single_same, single_same])
  · change z _ = _
    rw [key' (c := sSup (single i '' S)), map_sSup, Set.image_image]
    refine (map_sSup (evalHom A i) _).trans ?_
    rw [Set.image_image]
    exact congrArg sSup ((Set.image_congr fun a _ => single_same i a).trans (Set.image_id' S))

variable {C : Type v} [Frame C]

/-- The down-set of an element of a frame is a frame. -/
instance instFrameIic (a : C) : Frame (Set.Iic a) := .ofMinimalAxioms
  { inf_sSup_le_iSup_inf := fun b S => by
      rw [← Subtype.coe_le_coe]
      change b.1 ⊓ ((sSup S : Set.Iic a) : C) ≤ _
      rw [Set.Iic.coe_sSup, inf_sSup_eq, iSup_image]
      simp only [Set.Iic.coe_iSup]
      exact le_rfl }

/-- The frame homomorphism `x ↦ x ⊓ a` onto `↓a`. -/
def infHom (a : C) : FrameHom C (Set.Iic a) where
  toFun b := ⟨b ⊓ a, inf_le_right⟩
  map_inf' b c := Subtype.ext (inf_inf_distrib_right b c a)
  map_top' := Subtype.ext (top_inf_eq a)
  map_sSup' S := Subtype.ext <| by
    rw [Set.Iic.coe_sSup, Set.image_image]
    exact sSup_inf_eq.trans sSup_image.symm

/-- The up-set of an element of a frame is a complete lattice. Its joins are those of the frame,
except for the empty join, which is `a`. -/
instance instCompleteLatticeIci (a : C) : CompleteLattice (Set.Ici a) :=
  { (inferInstance : Lattice (Set.Ici a)), (inferInstance : BoundedOrder (Set.Ici a)) with
    sSup := fun S => ⟨a ⊔ sSup (Subtype.val '' S), le_sup_left⟩
    sInf := fun S => ⟨sInf (Subtype.val '' S), le_sInf (Set.forall_mem_image.2 fun x _ => x.2)⟩
    isLUB_sSup := fun _ => ⟨fun x hx => le_sup_of_le_right (le_sSup ⟨x, hx, rfl⟩),
      fun x hx => sup_le x.2 (sSup_le (Set.forall_mem_image.2 fun _ hy => hx hy))⟩
    isGLB_sInf := fun _ => ⟨fun x hx => sInf_le ⟨x, hx, rfl⟩,
      fun _ hx => le_sInf (Set.forall_mem_image.2 fun _ hy => hx hy)⟩ }

/-- The up-set of an element of a frame is a frame. -/
instance instFrameIci (a : C) : Frame (Set.Ici a) := .ofMinimalAxioms
  { inf_sSup_le_iSup_inf := fun b S => by
      rw [← Subtype.coe_le_coe]
      change b.1 ⊓ (a ⊔ sSup (Subtype.val '' S)) ≤ _
      rw [inf_sup_left, inf_sSup_eq, iSup_image]
      refine sup_le (inf_le_right.trans (Subtype.property _)) (iSup₂_le fun c hc => ?_)
      exact Subtype.coe_le_coe.2 (le_iSup₂ (f := fun c (_ : c ∈ S) => b ⊓ c) c hc) }

/-- The frame homomorphism `x ↦ x ⊔ a` onto `↑a`. -/
def supHom (a : C) : FrameHom C (Set.Ici a) where
  toFun b := ⟨b ⊔ a, le_sup_right⟩
  map_inf' b c := Subtype.ext (sup_inf_right b c a)
  map_top' := Subtype.ext (top_sup_eq a)
  map_sSup' S := Subtype.ext <| by
    change sSup S ⊔ a = a ⊔ sSup (Subtype.val '' _)
    rw [Set.image_image, sup_comm]
    refine le_antisymm (sup_le_sup_left (sSup_le fun b hb =>
      le_sup_left.trans (le_sSup (Set.mem_image_of_mem (fun x => x ⊔ a) hb))) a)
      (sup_le le_sup_left (sSup_le (Set.forall_mem_image.2 fun b hb => ?_)))
    exact sup_le (le_sup_of_le_right (le_sSup hb)) le_sup_left

/-- A frame homomorphism with `g a = ⊤` restricts to `↓a`. -/
def restrictIic (a : C) (g : FrameHom C B) (h : g a = ⊤) : FrameHom (Set.Iic a) B where
  toFun b := g b.1
  map_inf' _ _ := map_inf g _ _
  map_top' := h
  map_sSup' S := by rw [Set.Iic.coe_sSup, map_sSup, Set.image_image]

end Frames

namespace TopSystem

section Sum

variable {ι : Type w}

/-- Definition 6.3.1. The topological sum of a family of systems. -/
def sum (D : ι → TopSystem.{u, v}) : TopSystem.{max w u, max w v} where
  pt := Σ i, (D i).pt
  Ω := ∀ i, (D i).Ω
  sat x := ((D x.1).sat x.2).comp (evalHom _ x.1)

variable {D : ι → TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

theorem sum_sat (i : ι) (x : (D i).pt) (a : ∀ i, (D i).Ω) :
    (sum D).sat ⟨i, x⟩ a ↔ (D i).sat x (a i) := Iff.rfl

/-- Definition 6.3.1. The injections. -/
def sumIn (D : ι → TopSystem.{u, v}) (i : ι) : Hom (D i) (sum D) where
  pt x := ⟨i, x⟩
  Ω := evalHom _ i
  sat_iff _ _ := Iff.rfl

/-- The map out of a sum given by a family of maps. -/
def sumDesc (f : ∀ i, Hom (D i) E) : Hom (sum D) E where
  pt x := (f x.1).pt x.2
  Ω := piHom fun i => (f i).Ω
  sat_iff x c := (f x.1).sat_iff x.2 c

/-- Theorem 6.3.2 (ii). The universal property of the sum. -/
theorem existsUnique_sumDesc (f : ∀ i, Hom (D i) E) :
    ∃! g : Hom (sum D) E, ∀ i, sumIn D i ⨾ g = f i := by
  refine ⟨sumDesc f, fun _ => rfl, fun g hg => Hom.ext (funext fun x => ?_) (FrameHom.ext fun c =>
    funext fun i => ?_)⟩
  · exact congrFun (congrArg Hom.pt (hg x.1)) x.2
  · exact DFunLike.congr_fun (congrArg Hom.Ω (hg i)) c

/-- The nullary sum is initial. -/
theorem existsUnique_hom_sum_of_isEmpty [IsEmpty ι] : ∃! _ : Hom (sum D) E, True := by
  obtain ⟨g, -, hg⟩ := existsUnique_sumDesc (D := D) (E := E) isEmptyElim
  exact ⟨g, trivial, fun k _ => hg k isEmptyElim⟩

/-- Theorem 6.3.2 (i). The injections are embeddings. -/
theorem isEmbedding_sumIn (i : ι) : (sumIn D i).IsEmbedding where
  pt_injective := sigma_mk_injective (β := fun i => (D i).pt)
  Ω_surjective a := ⟨single (A := fun i => (D i).Ω) i a, single_same (A := fun i => (D i).Ω) i a⟩

theorem sum_sat_single {i j : ι} (x : (D j).pt) (a : (D i).Ω) :
    (D j).sat x (single (A := fun i => (D i).Ω) i a j) ↔ ∃ h : j = i, (D i).sat (h ▸ x) a := by
  by_cases h : j = i
  · subst h; simp
  · simp [single_ne h, h]

/-- Proposition 6.3.3 (i). -/
theorem IsSpatial.sum (h : ∀ i, (D i).IsSpatial) : (TopSystem.sum D).IsSpatial :=
  ((isSpatial_tfae _).out 1 3 :).2 fun _ _ hab i =>
    (h i).le_of_forall_sat fun x hx => hab ⟨i, x⟩ hx

/-- Proposition 6.3.3 (ii). -/
theorem IsLocalic.sum (h : ∀ i, (D i).IsLocalic) : (TopSystem.sum D).IsLocalic := by
  rw [isLocalic_iff_bijective]
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    have key (a : ∀ i, (D i).Ω) : (D i).sat x (a i) ↔ (D j).sat y (a j) :=
      Iff.of_eq (DFunLike.congr_fun hxy a)
    obtain ⟨rfl, -⟩ := (sum_sat_single y (⊤ : (D i).Ω)).1
      ((key _).1 ((sum_sat_single x ⊤).2 ⟨rfl, sat_top⟩))
    have : x = y := (isLocalic_iff_bijective.1 (h j)).1 <| FrameHom.ext fun a => propext <| by
      simpa using key (single j a)
    rw [this]
  · intro z
    obtain ⟨i, x', hx'⟩ := exists_comp_evalHom_eq (A := fun i => (D i).Ω) z
    obtain ⟨x, rfl⟩ := (isLocalic_iff_bijective.1 (h i)).2 x'
    exact ⟨⟨i, x⟩, hx'⟩

/-- The sum of spaces is the disjoint union space. -/
noncomputable def sumOfSpaceHomeo (X : ι → Type u) [∀ i, TopologicalSpace (X i)] :
    Homeo (sum fun i => ofSpace (X i)) (ofSpace (Σ i, X i)) :=
  Homeo.ofBijective
    (sumDesc fun i => (homSpaceEquiv (X i) (Σ i, X i)).symm ⟨Sigma.mk i, continuous_sigmaMk⟩)
    ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
    ⟨fun _ _ h => Opens.ext (Set.ext fun x =>
        Set.ext_iff.1 (congrArg (fun W : Opens (X x.1) => (W : Set (X x.1))) (congrFun h x.1)) x.2),
      fun U => ⟨(⟨{x | x.2 ∈ (show Opens (X x.1) from U x.1)},
        isOpen_sigma_iff.2 fun i => Opens.isOpen (U i)⟩ : Opens (Σ i, X i)), rfl⟩⟩

end Sum

section OpenPart

variable (D : TopSystem.{u, v})

/-- The open subsystem given by an open `a`: its points are those satisfying `a`, its frame
of opens is `↓a`. -/
def openPart (a : D.Ω) : TopSystem.{u, v} where
  pt := D.extent a
  Ω := Set.Iic a
  sat x := restrictIic a (D.sat x) (eq_true x.2)

/-- The inclusion of an open subsystem; on opens it is `b ↦ b ⊓ a`. -/
def openIncl (a : D.Ω) : Hom (D.openPart a) D where
  pt := Subtype.val
  Ω := infHom a
  sat_iff x _ := sat_inf.trans (and_iff_left x.2)

variable {D} {E : TopSystem.{u₁, v₁}}

theorem isEmbedding_openIncl (a : D.Ω) : (D.openIncl a).IsEmbedding :=
  ⟨Subtype.val_injective, fun b => ⟨b.1, Subtype.ext (inf_eq_left.2 b.2)⟩⟩

/-- A map landing in the open `a` factors through the open subsystem. -/
def openLift (a : D.Ω) (g : Hom E D) (h : g.Ω a = ⊤) : Hom E (D.openPart a) where
  pt y := ⟨g.pt y, (g.sat_iff y a).1 (by rw [h]; exact sat_top)⟩
  Ω := restrictIic a g.Ω h
  sat_iff y b := g.sat_iff y b.1

theorem openLift_openIncl (a : D.Ω) (g : Hom E D) (h : g.Ω a = ⊤) :
    openLift a g h ⨾ D.openIncl a = g :=
  Hom.ext rfl <| FrameHom.ext fun b => by
    change g.Ω (b ⊓ a) = g.Ω b
    rw [map_inf, h, inf_top_eq]

end OpenPart

section Decomposition

variable {ι : Type w} {D : TopSystem.{u, v}}

/-- A family of pairwise disjoint opens with join `⊤`. -/
structure IsPartition (a : ι → D.Ω) : Prop where
  inf_eq_bot : ∀ i j, i ≠ j → a i ⊓ a j = ⊥
  iSup_eq_top : ⨆ i, a i = ⊤

/-- For two opens, a partition is a complementary pair. -/
theorem isPartition_cond_iff {a b : D.Ω} :
    IsPartition (fun t : Bool => cond t a b) ↔ IsCompl a b := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · exact fun h => ⟨h.1 true false (by simp), by simpa [iSup_bool_eq] using h.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by simpa [iSup_bool_eq] using h2⟩
    rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, (inf_comm b a).trans h1, h1, (h rfl).elim]

/-- Proposition 6.3.4. A partition of `⊤` decomposes a system as the sum of the corresponding
open subsystems. -/
noncomputable def IsPartition.homeo {a : ι → D.Ω} (h : IsPartition a) :
    Homeo (sum fun i => D.openPart (a i)) D :=
  Homeo.ofBijective (sumDesc fun i => D.openIncl (a i))
    (by
      constructor
      · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ hxy
        obtain rfl : x = y := hxy
        obtain rfl : i = j := by
          by_contra hij
          have : D.sat x (a i ⊓ a j) := sat_inf.2 ⟨hx, hy⟩
          rw [h.1 i j hij] at this
          exact not_sat_bot this
        rfl
      · intro x
        have hx : D.sat x (⨆ i, a i) := by rw [h.2]; exact sat_top
        rw [map_iSup, iSup_Prop_eq] at hx
        obtain ⟨i, hi⟩ := hx
        exact ⟨⟨i, x, hi⟩, rfl⟩)
    (by
      constructor
      · intro b c hbc
        have key (i) : b ⊓ a i = c ⊓ a i := congrArg Subtype.val (congrFun hbc i)
        rw [← inf_top_eq b, ← inf_top_eq c, ← h.2, inf_iSup_eq, inf_iSup_eq]
        exact iSup_congr key
      · intro c
        refine ⟨⨆ i, (c i).1, funext fun j => Subtype.ext ?_⟩
        change (⨆ i, (c i).1) ⊓ a j = (c j).1
        rw [iSup_inf_eq]
        apply le_antisymm
        · refine iSup_le fun i => ?_
          by_cases hij : i = j
          · subst hij; exact inf_le_left
          · exact ((inf_le_inf_right _ (c i).2).trans (h.1 i j hij).le).trans bot_le
        · exact le_iSup_of_le j (le_inf le_rfl (c j).2))

theorem IsPartition.sumIn_homeo {a : ι → D.Ω} (h : IsPartition a) (i : ι) :
    sumIn _ i ⨾ h.homeo.hom = D.openIncl (a i) := rfl

variable {E : ι → TopSystem.{u₁, v₁}} (h : Homeo (sum E) D)

/-- The opens of `D` corresponding to the summands of a decomposition. -/
noncomputable def Homeo.summand (i : ι) : D.Ω := h.inv.Ω (single (A := fun i => (E i).Ω) i ⊤)

/-- Proposition 6.3.4. The summands of a decomposition form a partition of `⊤`. -/
theorem Homeo.isPartition_summand : IsPartition h.summand where
  inf_eq_bot i j hij := by
    refine (map_inf h.inv.Ω _ _).symm.trans ((congrArg h.inv.Ω ?_).trans (map_bot h.inv.Ω))
    refine (inf_single_top (A := fun i => (E i).Ω) j _).trans ?_
    rw [single_ne (Ne.symm hij), single_bot]; rfl
  iSup_eq_top := (map_iSup h.inv.Ω _).symm.trans <|
    (congrArg h.inv.Ω (iSup_single_top (A := fun i => (E i).Ω))).trans (map_top h.inv.Ω)

/-- The partition obtained from `IsPartition.homeo` is the one started with. -/
theorem IsPartition.summand_homeo {a : ι → D.Ω} (h : IsPartition a) : h.homeo.summand = a := by
  funext i
  have e : h.homeo.hom.Ω (a i) = single (A := fun i => Set.Iic (a i)) i ⊤ := by
    funext j
    refine Subtype.ext ?_
    change a i ⊓ a j = _
    by_cases hj : j = i
    · subst hj; rw [single_same]; exact inf_idem _
    · rw [single_ne hj]; exact h.1 i j (Ne.symm hj)
  exact (congrArg h.homeo.inv.Ω e).symm.trans (h.homeo.inv_Ω_hom_Ω (a i))

theorem Homeo.sumIn_Ω_summand (i : ι) : (sumIn E i ⨾ h.hom).Ω (h.summand i) = ⊤ :=
  (congrFun (h.hom_Ω_inv_Ω _) i).trans (single_same i ⊤)

/-- Proposition 6.3.4. Each summand of a decomposition is homeomorphic to the open subsystem
that corresponds to it. -/
noncomputable def Homeo.summandHomeo (i : ι) : Homeo (E i) (D.openPart (h.summand i)) :=
  Homeo.ofBijective (openLift _ (sumIn E i ⨾ h.hom) (h.sumIn_Ω_summand i))
    (by
      constructor
      · intro y y' hy
        have : h.hom.pt ⟨i, y⟩ = h.hom.pt ⟨i, y'⟩ := congrArg Subtype.val hy
        exact sigma_mk_injective (β := fun i => (E i).pt)
          (Function.LeftInverse.injective h.inv_pt_hom_pt this)
      · rintro ⟨x, hx⟩
        have hx' := (h.inv.sat_iff x _).1 hx
        rcases e : h.inv.pt x with ⟨j, y⟩
        rw [e] at hx'
        obtain ⟨rfl, -⟩ := (sum_sat_single y _).1 hx'
        exact ⟨y, Subtype.ext ((congrArg h.hom.pt e).symm.trans (h.hom_pt_inv_pt x))⟩)
    (by
      have hle {b : D.Ω} (hb : b ≤ h.summand i) :
          h.hom.Ω b = single (A := fun i => (E i).Ω) i (evalHom _ i (h.hom.Ω b)) := by
        refine Eq.trans ?_ (inf_single_top (A := fun i => (E i).Ω) i _)
        refine (inf_eq_left.2 ?_).symm
        exact (OrderHomClass.mono h.hom.Ω hb).trans (h.hom_Ω_inv_Ω _).le
      constructor
      · rintro ⟨b, hb⟩ ⟨c, hc⟩ hbc
        have e : evalHom (fun i => (E i).Ω) i (h.hom.Ω b) = evalHom _ i (h.hom.Ω c) := hbc
        refine Subtype.ext (Function.LeftInverse.injective h.inv_Ω_hom_Ω ?_)
        exact (hle hb).trans ((congrArg _ e).trans (hle hc).symm)
      · intro c
        refine ⟨⟨h.inv.Ω (single (A := fun i => (E i).Ω) i c), OrderHomClass.mono h.inv.Ω
          (le_single_iff.2 ⟨le_top, fun j hj => single_ne (A := fun i => (E i).Ω) hj c⟩)⟩, ?_⟩
        exact (congrFun (h.hom_Ω_inv_Ω _) i).trans (single_same (A := fun i => (E i).Ω) i c))

theorem Homeo.summandHomeo_openIncl (i : ι) :
    (h.summandHomeo i).hom ⨾ D.openIncl _ = sumIn E i ⨾ h.hom := openLift_openIncl _ _ _

end Decomposition

end TopSystem

end TopologyViaLogic
