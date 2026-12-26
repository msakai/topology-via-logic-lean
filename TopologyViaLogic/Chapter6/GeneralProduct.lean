module

public import TopologyViaLogic.Chapter6.Product

/-!
# Section 6.4: products of arbitrary families

The remarks "General products" at the end of Section 6.4. The book sketches a presentation of the
infinite tensor product whose generators are families almost all of whose components are `⊤`.
We present it instead by the subbasic opens `(i, a)`, with relations saying that each
`a ↦ (i, a)` is a frame homomorphism; it has the universal property of the coproduct.
-/

@[expose] public section

open Order

universe u v w u₁ v₁

namespace TopologyViaLogic

section Tensor

variable {ι : Type w} {A : ι → Type v} [∀ i, Frame (A i)] {C : Type v₁} [Frame C]

variable (A) in
/-- The equations saying that each `a ↦ (i, a)` is a frame homomorphism. -/
inductive ITensorRel : FreeFrame (Σ i, A i) → FreeFrame (Σ i, A i) → Prop
  | top (i : ι) : ITensorRel ⊤ (.of ⟨i, ⊤⟩)
  | inf (i : ι) (a b : A i) : ITensorRel (.of ⟨i, a⟩ ⊓ .of ⟨i, b⟩) (.of ⟨i, a ⊓ b⟩)
  | sSup (i : ι) (S : Set (A i)) : ITensorRel (⨆ a ∈ S, .of ⟨i, a⟩) (.of ⟨i, sSup S⟩)

theorem validates_iTensorRel_iff {φ : (Σ i, A i) → C} :
    Validates (SymmRel (ITensorRel A)) φ ↔
      ∀ i, φ ⟨i, ⊤⟩ = ⊤ ∧ (∀ a b, φ ⟨i, a ⊓ b⟩ = φ ⟨i, a⟩ ⊓ φ ⟨i, b⟩) ∧
        ∀ S, φ ⟨i, sSup S⟩ = ⨆ a ∈ S, φ ⟨i, a⟩ := by
  rw [validates_symmRel_iff]
  constructor
  · intro h i
    refine ⟨?_, fun a b => ?_, fun S => ?_⟩
    · simpa using (h _ _ (.top i)).symm
    · simpa using (h _ _ (.inf i a b)).symm
    · simpa [map_iSup] using (h _ _ (.sSup i S)).symm
  · rintro h _ _ (i | ⟨i, a, b⟩ | ⟨i, S⟩)
    · simp [(h i).1]
    · simp [(h i).2.1]
    · simp [map_iSup, (h i).2.2]

variable (A) in
/-- The tensor product of a family of frames. -/
def ITensor : Type (max w v) := Fr (SymmRel (ITensorRel A))

instance : Frame (ITensor A) := inferInstanceAs (Frame (Fr _))

variable (A) in
/-- The injections into the tensor product. -/
def iTensorIn (i : ι) : FrameHom (A i) (ITensor A) :=
  have h := validates_iTensorRel_iff.1 (Fr.validates_of (R := SymmRel (ITensorRel A))) i
  { toFun := fun a => Fr.of _ ⟨i, a⟩
    map_top' := h.1
    map_inf' := h.2.1
    map_sSup' := fun S => (h.2.2 S).trans sSup_image.symm }

theorem validates_iTensorRel (f : ∀ i, FrameHom (A i) C) :
    Validates (SymmRel (ITensorRel A)) fun p => f p.1 p.2 :=
  validates_iTensorRel_iff.2 fun i =>
    ⟨map_top (f i), map_inf (f i), fun S => (map_sSup (f i) S).trans sSup_image⟩

/-- The homomorphism out of the tensor product given by its restrictions. -/
def iTensorLift (f : ∀ i, FrameHom (A i) C) : FrameHom (ITensor A) C :=
  Fr.lift _ (validates_iTensorRel f)

@[simp] theorem iTensorLift_comp_in (f : ∀ i, FrameHom (A i) C) (i : ι) :
    (iTensorLift f).comp (iTensorIn A i) = f i :=
  FrameHom.ext fun a => Fr.lift_of _ (validates_iTensorRel f) ⟨i, a⟩

theorem iTensor_hom_ext {h k : FrameHom (ITensor A) C}
    (H : ∀ i, h.comp (iTensorIn A i) = k.comp (iTensorIn A i)) : h = k :=
  Fr.hom_ext fun p => DFunLike.congr_fun (H p.1) p.2

variable (A C) in
/-- The universal property of the tensor product of a family. -/
def iTensorHomEquiv : FrameHom (ITensor A) C ≃ ∀ i, FrameHom (A i) C where
  toFun h i := h.comp (iTensorIn A i)
  invFun f := iTensorLift f
  left_inv _ := iTensor_hom_ext fun _ => iTensorLift_comp_in _ _
  right_inv _ := funext fun _ => iTensorLift_comp_in _ _

end Tensor

section Initial

variable (B : Type v) [Frame B]

/-- The homomorphism from the frame `Prop`, the book's `2`. -/
def propHom : FrameHom Prop B where
  toFun p := ⨆ _ : p, ⊤
  map_top' := by simp
  map_inf' p q := by by_cases p <;> by_cases q <;> simp [*]
  map_sSup' S := by
    apply le_antisymm
    · refine iSup_le fun h => ?_
      obtain ⟨p, hp, h⟩ := sSup_Prop_eq.mp h
      exact (le_iSup_of_le h le_rfl).trans
        (le_sSup (Set.mem_image_of_mem (fun p : Prop => ⨆ _ : p, (⊤ : B)) hp))
    · refine sSup_le ?_
      rintro _ ⟨p, hp, rfl⟩
      exact iSup_le fun h => le_iSup_of_le (sSup_Prop_eq.mpr ⟨p, hp, h⟩) le_rfl

variable {B}

/-- The frame `Prop` is initial. -/
theorem propHom_ext (f g : FrameHom Prop B) : f = g := FrameHom.ext fun p => by
  rcases Classical.em p with h | h
  · rw [eq_true h]; exact (map_top f).trans (map_top g).symm
  · rw [eq_false h]; exact (map_bot f).trans (map_bot g).symm

end Initial

namespace TopSystem

variable {ι : Type w} {D : ι → TopSystem.{u, v}} {F : TopSystem.{u₁, v₁}}

/-- The topological product of a family of systems. -/
def pi (D : ι → TopSystem.{u, v}) : TopSystem.{max w u, max w v} where
  pt := ∀ i, (D i).pt
  Ω := ITensor fun i => (D i).Ω
  sat x := iTensorLift fun i => (D i).sat (x i)

/-- The projections. -/
def proj (D : ι → TopSystem.{u, v}) (i : ι) : Hom (pi D) (D i) where
  pt x := x i
  Ω := iTensorIn (fun i => (D i).Ω) i
  sat_iff x a := Iff.of_eq
    (DFunLike.congr_fun (iTensorLift_comp_in (fun i => (D i).sat (x i)) i) a)

/-- The map into a product given by its components. -/
def piLift (f : ∀ i, Hom F (D i)) : Hom F (pi D) where
  pt z i := (f i).pt z
  Ω := iTensorLift fun i => (f i).Ω
  sat_iff z c := by
    have : (F.sat z).comp (iTensorLift fun i => (f i).Ω) =
        iTensorLift fun i => (D i).sat ((f i).pt z) := by
      refine iTensor_hom_ext fun i => ?_
      rw [iTensorLift_comp_in]
      refine FrameHom.ext fun a => ?_
      change F.sat z ((iTensorLift fun i => (f i).Ω).comp (iTensorIn _ i) a) = _
      rw [iTensorLift_comp_in]
      exact propext ((f i).sat_iff z a)
    exact Iff.of_eq (DFunLike.congr_fun this c)

/-- The universal property of the product of a family of systems. -/
theorem existsUnique_piLift (f : ∀ i, Hom F (D i)) :
    ∃! h : Hom F (pi D), ∀ i, h ⨾ proj D i = f i := by
  have h (i) : piLift f ⨾ proj D i = f i := Hom.ext rfl (iTensorLift_comp_in _ i)
  refine ⟨piLift f, h, fun k hk => Hom.ext (funext fun z => funext fun i => ?_)
    (iTensor_hom_ext fun i => ?_)⟩
  · exact congrFun (congrArg Hom.pt (hk i)) z
  · exact (congrArg Hom.Ω (hk i)).trans (congrArg Hom.Ω (h i)).symm

/-- A product of localic systems is localic. -/
theorem IsLocalic.pi (h : ∀ i, (D i).IsLocalic) : (TopSystem.pi D).IsLocalic :=
  have h' : Function.Bijective fun x : ∀ i, (D i).pt =>
      (iTensorHomEquiv (fun i => (D i).Ω) Prop).symm (Pi.map (fun i => (D i).sat) x) :=
    (Equiv.bijective _).comp (.piMap fun i => isLocalic_iff_bijective.1 (h i))
  isLocalic_iff_bijective.2 h'

/-- The one-point system with frame of opens `Prop`. -/
def terminal : TopSystem.{0, 0} := ⟨Unit, Prop, fun _ => FrameHom.id _⟩

/-- The nullary product is final: every system has a unique map to `terminal`. -/
theorem existsUnique_hom_terminal (F : TopSystem.{u₁, v₁}) : ∃! _ : Hom F terminal, True :=
  have hk (z) : (F.sat z).comp (propHom F.Ω) = FrameHom.id _ := propHom_ext _ _
  ⟨⟨fun _ => (), propHom F.Ω, fun z p => Iff.of_eq (DFunLike.congr_fun (hk z) p)⟩, trivial,
    fun _ _ => Hom.ext rfl (propHom_ext _ _)⟩

end TopSystem

end TopologyViaLogic
