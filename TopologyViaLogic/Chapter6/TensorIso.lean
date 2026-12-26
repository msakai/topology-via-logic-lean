module

public import TopologyViaLogic.Chapter6.GeneralProduct

/-!
# Chapter 6, Exercises 7, 9 and 10: computing tensor products

* Exercise 7: the tensor product is commutative and associative, with unit `Prop`. We do not go on
  to define a symmetric monoidal category, which the book mentions in small print.
* Exercise 9: the tensor product of two power sets is the power set of the product. The proof works
  for all systems in which every point has a least open.
* Exercise 10: a presentation of a tensor product is obtained by putting presentations of the
  factors side by side.
-/

@[expose] public section

open Order TopologicalSpace

universe u v w u₁ v₁ u₂

namespace TopologyViaLogic

section Isomorphisms

variable {A : Type u} [Frame A] {B : Type v} [Frame B] {C : Type w} [Frame C]

@[simp] theorem tensorLift_inl (f : FrameHom A C) (g : FrameHom B C) (a : A) :
    tensorLift f g (tensorInl A B a) = f a := DFunLike.congr_fun (tensorLift_comp_inl f g) a

@[simp] theorem tensorLift_inr (f : FrameHom A C) (g : FrameHom B C) (b : B) :
    tensorLift f g (tensorInr A B b) = g b := DFunLike.congr_fun (tensorLift_comp_inr f g) b

variable (A B C)

/-- Exercise 7. `A ⊗ B ≅ B ⊗ A`. -/
def tensorComm : Tensor A B ≃o Tensor B A :=
  orderIsoOfInverse (tensorLift (tensorInr B A) (tensorInl B A))
    (tensorLift (tensorInr A B) (tensorInl A B))
    (tensor_hom_ext (FrameHom.ext fun _ => by simp) (FrameHom.ext fun _ => by simp))
    (tensor_hom_ext (FrameHom.ext fun _ => by simp) (FrameHom.ext fun _ => by simp))

/-- Exercise 7. `A ⊗ 2 ≅ A`. -/
def tensorProp : Tensor A Prop ≃o A :=
  orderIsoOfInverse (tensorLift (.id A) (propHom A)) (tensorInl A Prop)
    (tensor_hom_ext (FrameHom.ext fun _ => by simp) (propHom_ext _ _))
    (tensorLift_comp_inl _ _)

/-- Exercise 7. `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)`. -/
def tensorAssoc : Tensor (Tensor A B) C ≃o Tensor A (Tensor B C) :=
  orderIsoOfInverse
    (tensorLift
      (tensorLift (tensorInl _ _) ((tensorInr _ _).comp (tensorInl B C)))
      ((tensorInr _ _).comp (tensorInr B C)))
    (tensorLift ((tensorInl _ _).comp (tensorInl A B))
      (tensorLift ((tensorInl _ _).comp (tensorInr A B)) (tensorInr _ _)))
    (tensor_hom_ext (tensor_hom_ext (FrameHom.ext fun _ => by simp) (FrameHom.ext fun _ => by simp))
      (FrameHom.ext fun _ => by simp))
    (tensor_hom_ext (FrameHom.ext fun _ => by simp)
      (tensor_hom_ext (FrameHom.ext fun _ => by simp) (FrameHom.ext fun _ => by simp)))

variable {A B C}

theorem tensorComm_tmul (a : A) (b : B) : tensorComm A B (tmul a b) = tmul b a :=
  (tensorLift_tmul _ _ a b).trans ((inf_comm _ _).trans (tmul_eq_inf b a).symm)

theorem tensorProp_tmul_true (a : A) : tensorProp A (tmul a True) = a := tensorLift_inl _ _ a

theorem tensorAssoc_tmul (a : A) (b : B) (c : C) :
    tensorAssoc A B C (tmul (tmul a b) c) = tmul a (tmul b c) := by
  refine (tensorLift_tmul _ _ _ _).trans ?_
  rw [tensorLift_tmul, inf_assoc, tmul_eq_inf a, tmul_eq_inf b, map_inf]
  rfl

end Isomorphisms

namespace TopSystem

section Discrete

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

theorem IsSpatial.eq_iSup_of_least (hD : D.IsSpatial) {p : D.pt → D.Ω}
    (hp : ∀ x a, D.sat x a ↔ p x ≤ a) (a : D.Ω) : a = ⨆ x : {x // D.sat x a}, p x.1 := by
  refine le_antisymm (hD.le_of_forall_sat fun x hx => ?_) (iSup_le fun x => (hp _ _).1 x.2)
  exact (hp _ _).2 (le_iSup_of_le ⟨x, hx⟩ le_rfl)

/-- If every point of the spatial systems `D` and `E` has a least open, then their product is
spatial. -/
theorem isSpatial_prod_of_least (hD : D.IsSpatial) (hE : E.IsSpatial) {p : D.pt → D.Ω}
    {q : E.pt → E.Ω} (hp : ∀ x a, D.sat x a ↔ p x ≤ a) (hq : ∀ y b, E.sat y b ↔ q y ≤ b) :
    (prod D E).IsSpatial := by
  refine ((isSpatial_tfae _).out 1 3 :).2 fun (c d : Tensor D.Ω E.Ω) h => ?_
  refine (iSup_tmul_le c).symm.trans_le (iSup_le fun ⟨⟨a, b⟩, hab⟩ => ?_)
  change tmul a b ≤ d
  rw [hD.eq_iSup_of_least hp a, hE.eq_iSup_of_least hq b, iSup, sSup_tmul, iSup_range]
  refine iSup_le fun x => ?_
  rw [iSup, tmul_sSup, iSup_range]
  refine iSup_le fun y => ?_
  have hd : (prod D E).sat (x.1, y.1) d := h _ (sat_mono (D := prod D E) hab
    ((prod_sat_tmul _ _ _ _).2 ⟨x.2, y.2⟩))
  rw [← iSup_tmul_le d] at hd
  obtain ⟨r, hx, hy⟩ := (prod_sat_iSup _ _ _ _).1 hd
  exact (tmul_mono ((hp _ _).1 hx) ((hq _ _).1 hy)).trans r.2

/-- The discrete system on a set, with all subsets as opens. -/
def discrete (X : Type u) : TopSystem.{u, u} where
  pt := X
  Ω := Set X
  sat x :=
    { toFun := fun S => x ∈ S
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_sSup' := fun S => propext <| by
        simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, sSup_image, iSup_Prop_eq, exists_prop] }

theorem discrete_sat_iff {X : Type u} (x : X) (S : Set X) : (discrete X).sat x S ↔ {x} ≤ S :=
  Set.singleton_subset_iff.symm

theorem isSpatial_discrete (X : Type u) : (discrete X).IsSpatial :=
  ((isSpatial_tfae _).out 1 3 :).2 fun _ _ h x hx => h x hx

variable (X : Type u) (Y : Type v)

/-- Exercise 9. The homomorphism `℘X ⊗ ℘Y → ℘(X × Y)` that takes `S ⊗ T` to `S × T`. -/
def powersetTensorHom : FrameHom (Tensor (Set X) (Set Y)) (Set (X × Y)) where
  toFun c := {p | (prod (discrete X) (discrete Y)).sat p c}
  map_inf' _ _ := Set.ext fun _ => sat_inf (D := prod (discrete X) (discrete Y))
  map_top' := Set.ext fun _ => iff_of_true (sat_top (D := prod (discrete X) (discrete Y))) trivial
  map_sSup' S := Set.ext fun p =>
    (sat_sSup (D := prod (discrete X) (discrete Y)) (x := p) S).trans
      ⟨fun ⟨c, hc, h⟩ => Set.mem_sUnion.2 ⟨_, ⟨c, hc, rfl⟩, h⟩, fun h => by
        obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := Set.mem_sUnion.1 h
        exact ⟨c, hc, h⟩⟩

variable {X Y}

theorem powersetTensorHom_tmul (S : Set X) (T : Set Y) :
    powersetTensorHom X Y (tmul S T) = S ×ˢ T :=
  Set.ext fun p =>
    (prod_sat_tmul (D := discrete X) (E := discrete Y) p.1 p.2 S T).trans Set.mem_prod.symm

theorem powersetTensorHom_le_iff {c d : Tensor (Set X) (Set Y)} :
    powersetTensorHom X Y c ≤ powersetTensorHom X Y d ↔ c ≤ d :=
  ⟨fun h => (isSpatial_prod_of_least (isSpatial_discrete X) (isSpatial_discrete Y)
    discrete_sat_iff discrete_sat_iff).le_of_forall_sat fun _ hx => h hx,
    fun h => OrderHomClass.mono (powersetTensorHom X Y) h⟩

theorem powersetTensorHom_surjective : Function.Surjective (powersetTensorHom X Y) := fun W => by
  refine ⟨⨆ p : W, tmul {p.1.1} {p.1.2}, (map_iSup (powersetTensorHom X Y) _).trans ?_⟩
  simp only [powersetTensorHom_tmul, Set.singleton_prod_singleton]
  exact Set.iUnion_of_singleton_coe W

variable (X Y)

/-- Exercise 9. `℘X ⊗ ℘Y ≅ ℘(X × Y)`. -/
noncomputable def powersetTensorIso : Tensor (Set X) (Set Y) ≃o Set (X × Y) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (powersetTensorHom X Y) fun _ _ =>
    powersetTensorHom_le_iff) powersetTensorHom_surjective

theorem powersetTensorIso_tmul (S : Set X) (T : Set Y) :
    powersetTensorIso X Y (tmul S T) = S ×ˢ T := powersetTensorHom_tmul S T

/-- Exercise 9. The topological product of discrete spaces is spatial. -/
theorem isSpatial_prod_of_discreteTopology [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] [DiscreteTopology Y] : (prod (ofSpace X) (ofSpace Y)).IsSpatial :=
  isSpatial_prod_of_least (isSpatial_ofSpace X) (isSpatial_ofSpace Y)
    (p := fun x : X => (⟨{x}, isOpen_discrete _⟩ : Opens X))
    (q := fun y : Y => (⟨{y}, isOpen_discrete _⟩ : Opens Y))
    (fun _ _ => Set.singleton_subset_iff.symm) fun _ _ => Set.singleton_subset_iff.symm

/-- Exercise 9. The product of two discrete spaces is a discrete space: `X × Y` has the discrete
topology by an instance of Mathlib. -/
noncomputable def prodDiscreteHomeo [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] [DiscreteTopology Y] :
    Homeo (prod (ofSpace X) (ofSpace Y)) (@ofSpace (X × Y) ⊥) :=
  (isSpatial_prod_of_discreteTopology X Y).homeoSpat.trans
    ((spatProdHomeo X Y).trans (homeoOfTopologyEq (DiscreteTopology.eq_bot (α := X × Y))))

end Discrete

end TopSystem

section Presentation

variable {ι : Type w} {G : ι → Type u} {A : ι → Type v} [∀ i, Frame (A i)]
  {R : ∀ i, FreeFrame (G i) → FreeFrame (G i) → Prop} {γ : ∀ i, G i → A i}
  {B : Type u₂} [Frame B]

/-- Exercise 10. The union of the relations `R i`, on the disjoint union of the sets of
generators. -/
inductive SigmaRel (R : ∀ i, FreeFrame (G i) → FreeFrame (G i) → Prop) :
    FreeFrame (Σ i, G i) → FreeFrame (Σ i, G i) → Prop
  | mk (i : ι) (x y : FreeFrame (G i)) (h : R i x y) :
      SigmaRel R (FreeFrame.lift (fun g => .of ⟨i, g⟩) x) (FreeFrame.lift (fun g => .of ⟨i, g⟩) y)

theorem validates_sigmaRel_iff {φ : (Σ i, G i) → B} :
    Validates (SigmaRel R) φ ↔ ∀ i, Validates (R i) fun g => φ ⟨i, g⟩ := by
  have key (i) (x : FreeFrame (G i)) :
      FreeFrame.lift φ (FreeFrame.lift (fun g => .of ⟨i, g⟩) x) =
        FreeFrame.lift (fun g => φ ⟨i, g⟩) x := by
    rw [← FreeFrame.lift_comp]
    exact congrArg (FreeFrame.lift · x) (funext fun g => FreeFrame.lift_of φ _)
  constructor
  · intro h i x y hxy
    rw [← key, ← key]
    exact h _ _ (.mk i x y hxy)
  · rintro h _ _ ⟨i, x, y, hxy⟩
    rw [key, key]
    exact h i x y hxy

/-- Exercise 10. A tensor product is presented by the presentations of its factors put side by
side. -/
theorem isPresentedBy_sigmaRel (h : ∀ i, IsPresentedBy (R i) (γ i)) :
    IsPresentedBy (SigmaRel R) fun g : Σ i, G i => iTensorIn A g.1 (γ g.1 g.2) := by
  have hv : Validates (SigmaRel R) fun g : Σ i, G i => iTensorIn A g.1 (γ g.1 g.2) :=
    validates_sigmaRel_iff.2 fun i x y hxy => by
      have e (x) : FreeFrame.lift (fun g => iTensorIn A i (γ i g)) x =
          iTensorIn A i (FreeFrame.lift (γ i) x) := FreeFrame.lift_comp (iTensorIn A i) (γ i) x
      rw [e, e]
      exact OrderHomClass.mono (iTensorIn A i) ((h i).1 x y hxy)
  have hR := validates_sigmaRel_iff.1 (Fr.validates_of (R := SigmaRel R))
  choose f hf _ using fun i => (h i).existsUnique_lift _ (hR i)
  have hk (i) (a : A i) : iTensorLift f (iTensorIn A i a) = f i a :=
    DFunLike.congr_fun (iTensorLift_comp_in f i) a
  refine .of_inverse hv (iTensorLift f) (fun g => (hk _ _).trans (hf _ _)) fun c => ?_
  have : (Fr.lift _ hv).comp (iTensorLift f) = .id _ := iTensor_hom_ext fun i => by
    obtain ⟨k, -, uniq⟩ := (h i).existsUnique_lift _ (validates_sigmaRel_iff.1 hv i)
    refine (uniq _ fun g => ?_).trans (uniq _ fun g => rfl).symm
    refine (congrArg (Fr.lift _ hv) ((hk i _).trans (hf i g))).trans ?_
    exact Fr.lift_of _ hv ⟨i, g⟩
  exact DFunLike.congr_fun this c

end Presentation

end TopologyViaLogic
