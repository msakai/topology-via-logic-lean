module

public import TopologyViaLogic.Chapter9.Countability
public import TopologyViaLogic.Chapter10.ReflectiveEmbedding

/-!
# Chapter 10, Exercise 9: inverse limits of topological systems

The book treats sequences `D₀ ← D₁ ← D₂ ← ⋯`. We allow diagrams over any preordered set, as needed
for Exercise 13; `InvSystem.ofSeq` turns a sequence into such a diagram, and
`InvSystem.seqPointEquiv` says that the points of the limit are then the sequences described in the
book.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ w

namespace TopologyViaLogic

/-- An inverse system of topological systems over a preordered set. -/
structure InvSystem (ι : Type w) [Preorder ι] where
  /-- The systems. -/
  obj : ι → TopSystem.{u, v}
  /-- The connecting maps. -/
  proj : ∀ {i j}, i ≤ j → TopSystem.Hom (obj j) (obj i)
  proj_refl : ∀ i, proj (le_refl i) = TopSystem.Hom.id _
  proj_trans : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k), proj (h.trans h') = proj h' ⨾ proj h

namespace InvSystem

open TopSystem

variable {ι : Type w} [Preorder ι] (S : InvSystem.{u, v} ι)

/-- The generators of the frame of the limit; `⟨i, a⟩` is the formal `Ωqᵢ(a)`. -/
abbrev Gen : Type (max w v) := Σ i, (S.obj i).Ω

/-- The relations of Exercise 9. -/
inductive LimRel : FreeFrame S.Gen → FreeFrame S.Gen → Prop
  | top (i) : LimRel ⊤ (.of ⟨i, ⊤⟩)
  | inf (i) (a b : (S.obj i).Ω) : LimRel (.of ⟨i, a⟩ ⊓ .of ⟨i, b⟩) (.of ⟨i, a ⊓ b⟩)
  | sSup (i) (T : Set (S.obj i).Ω) : LimRel (⨆ a ∈ T, .of ⟨i, a⟩) (.of ⟨i, sSup T⟩)
  | compat {i j} (h : i ≤ j) (a : (S.obj i).Ω) : LimRel (.of ⟨i, a⟩) (.of ⟨j, (S.proj h).Ω a⟩)

variable {S} in
theorem validates_limRel_iff {B : Type v₁} [Frame B] {φ : S.Gen → B} :
    Validates (SymmRel S.LimRel) φ ↔
      (∀ i, φ ⟨i, ⊤⟩ = ⊤) ∧ (∀ i a b, φ ⟨i, a ⊓ b⟩ = φ ⟨i, a⟩ ⊓ φ ⟨i, b⟩) ∧
      (∀ i T, φ ⟨i, sSup T⟩ = ⨆ a ∈ T, φ ⟨i, a⟩) ∧
      ∀ {i j} (h : i ≤ j) a, φ ⟨i, a⟩ = φ ⟨j, (S.proj h).Ω a⟩ := by
  rw [validates_symmRel_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i a b => ?_, fun i T => ?_, fun h' a => ?_⟩
    · simpa using (h _ _ (.top i)).symm
    · simpa using (h _ _ (.inf i a b)).symm
    · simpa [map_iSup] using (h _ _ (.sSup i T)).symm
    · simpa using h _ _ (.compat h' a)
  · rintro ⟨h1, h2, h3, h4⟩ _ _ (i | ⟨i, a, b⟩ | ⟨i, T⟩ | ⟨h, a⟩)
    · simp [h1]
    · simp only [map_inf, FreeFrame.lift_of, h2]
    · simp [map_iSup, h3]
    · simp only [FreeFrame.lift_of]
      exact h4 h a

/-- The frame of the limit. -/
def LimFrame : Type (max w v) := Fr (SymmRel S.LimRel)

instance : Frame S.LimFrame := inferInstanceAs (Frame (Fr _))

/-- The generators, as elements of the frame of the limit. -/
def limGen (g : S.Gen) : S.LimFrame := Fr.of (SymmRel S.LimRel) g

variable {S} in
theorem limFrame_le {B : Type v₁} [Frame B] {φ ψ : FrameHom S.LimFrame B}
    (h : ∀ g, φ (S.limGen g) ≤ ψ (S.limGen g)) (U : S.LimFrame) : φ U ≤ ψ U :=
  Fr.le_of_forall_of_le (R := SymmRel S.LimRel) (h := φ) (k := ψ) h U

/-- The frame homomorphism out of the limit given by a compatible family. -/
def limLift {B : Type v₁} [Frame B] (φ : ∀ i, FrameHom (S.obj i).Ω B)
    (hφ : ∀ i j (h : i ≤ j) a, φ j ((S.proj h).Ω a) = φ i a) : FrameHom S.LimFrame B :=
  Fr.lift (fun g => φ g.1 g.2) <| validates_limRel_iff.2
    ⟨fun i => map_top (φ i), fun i => map_inf (φ i), fun i T => by rw [map_sSup, sSup_image],
      fun h a => (hφ _ _ h a).symm⟩

theorem limLift_gen {B : Type v₁} [Frame B] (φ : ∀ i, FrameHom (S.obj i).Ω B)
    (hφ : ∀ i j (h : i ≤ j) a, φ j ((S.proj h).Ω a) = φ i a) (g : S.Gen) :
    S.limLift φ hφ (S.limGen g) = φ g.1 g.2 := Fr.lift_of _ _ _

theorem limGen_validates : Validates (SymmRel S.LimRel) S.limGen :=
  Fr.validates_of (R := SymmRel S.LimRel)

theorem exists_eq_iSup (U : S.LimFrame) :
    ∃ J : Set (Finset S.Gen), (⨆ s : J, s.1.inf S.limGen) = U := by
  obtain ⟨a, rfl⟩ := Fr.mk_surjective U
  refine ⟨{s | OrderDual.toDual s ∈ a.toLowerSet}, ?_⟩
  conv_rhs => rw [FreeFrame.eq_iSup a, map_iSup]
  exact iSup_congr fun s => (map_finset_inf (Fr.mk (SymmRel S.LimRel)) s.1 FreeFrame.of).symm

/-- The homomorphism `Ωqᵢ`. -/
def limIn (i : ι) : FrameHom (S.obj i).Ω S.LimFrame where
  toFun a := S.limGen ⟨i, a⟩
  map_top' := (validates_limRel_iff.1 S.limGen_validates).1 i
  map_inf' := (validates_limRel_iff.1 S.limGen_validates).2.1 i
  map_sSup' T := by rw [(validates_limRel_iff.1 S.limGen_validates).2.2.1 i, sSup_image]

/-- Exercise 9: the limit of an inverse system. Its points are the compatible families. -/
def lim : TopSystem.{max w u, max w v} where
  pt := {x : ∀ i, (S.obj i).pt // ∀ {i j} (h : i ≤ j), (S.proj h).pt (x j) = x i}
  Ω := S.LimFrame
  sat x := S.limLift (fun i => (S.obj i).sat (x.1 i)) fun _ _ h a => propext <| by
    rw [(S.proj h).sat_iff, x.2 h]

theorem lim_sat_gen (x : S.lim.pt) (g : S.Gen) :
    S.lim.sat x (S.limGen g) ↔ (S.obj g.1).sat (x.1 g.1) g.2 :=
  Iff.of_eq (S.limLift_gen (fun i => (S.obj i).sat (x.1 i)) (fun i j h a => propext <| by
    rw [(S.proj h).sat_iff, x.2 h]) g)

/-- The projections of the limit. -/
def q (i : ι) : Hom S.lim (S.obj i) where
  pt x := x.1 i
  Ω := S.limIn i
  sat_iff x a := S.lim_sat_gen x ⟨i, a⟩

theorem q_pt (i : ι) (x : S.lim.pt) : (S.q i).pt x = x.1 i := rfl

theorem q_proj {i j : ι} (h : i ≤ j) : S.q j ⨾ S.proj h = S.q i :=
  Hom.ext (funext fun x => x.2 h) (FrameHom.ext fun a =>
    ((validates_limRel_iff.1 S.limGen_validates).2.2.2 h a).symm)

theorem q_Ω (i : ι) (a : (S.obj i).Ω) : (S.q i).Ω a = S.limGen ⟨i, a⟩ := rfl

variable {S}

theorem limLift_q {B : Type v₁} [Frame B] (φ : ∀ i, FrameHom (S.obj i).Ω B)
    (hφ : ∀ i j (h : i ≤ j) a, φ j ((S.proj h).Ω a) = φ i a) (i : ι) (a : (S.obj i).Ω) :
    S.limLift φ hφ ((S.q i).Ω a) = φ i a := S.limLift_gen φ hφ ⟨i, a⟩

/-- Homomorphisms out of the frame of the limit are compared on the `Ωqᵢ(a)`. -/
theorem lim_hom_le {B : Type v₁} [Frame B] {φ ψ : FrameHom S.lim.Ω B}
    (h : ∀ i a, φ ((S.q i).Ω a) ≤ ψ ((S.q i).Ω a)) (U : S.lim.Ω) : φ U ≤ ψ U :=
  limFrame_le (φ := φ) (ψ := ψ) (fun g => h g.1 g.2) U

section Universal

variable {E : TopSystem.{u₁, v₁}}

/-- Exercise 9 (i), existence. -/
def limMap (r : ∀ i, Hom E (S.obj i)) (hr : ∀ i j (h : i ≤ j), r j ⨾ S.proj h = r i) :
    Hom E S.lim where
  pt x := ⟨fun i => (r i).pt x, fun h => congrFun (congrArg Hom.pt (hr _ _ h)) x⟩
  Ω := S.limLift (fun i => (r i).Ω) fun _ _ h a => DFunLike.congr_fun (congrArg Hom.Ω (hr _ _ h)) a
  sat_iff x U := by
    let y : S.lim.pt := ⟨fun i => (r i).pt x, fun h => congrFun (congrArg Hom.pt (hr _ _ h)) x⟩
    let φ : FrameHom S.LimFrame Prop := (E.sat x).comp
      (S.limLift (fun i => (r i).Ω) fun _ _ h a => DFunLike.congr_fun (congrArg Hom.Ω (hr _ _ h)) a)
    let ψ : FrameHom S.LimFrame Prop := S.lim.sat y
    have h (g : S.Gen) : φ (S.limGen g) = ψ (S.limGen g) :=
      (congrArg (E.sat x) (S.limLift_gen _ _ g)).trans
        (propext (((r g.1).sat_iff x g.2).trans (S.lim_sat_gen y g).symm))
    exact ⟨limFrame_le (φ := φ) (ψ := ψ) (fun g => (h g).le) U,
      limFrame_le (φ := ψ) (ψ := φ) (fun g => (h g).ge) U⟩

theorem limMap_q (r : ∀ i, Hom E (S.obj i)) (hr : ∀ i j (h : i ≤ j), r j ⨾ S.proj h = r i)
    (i : ι) : limMap r hr ⨾ S.q i = r i :=
  Hom.ext rfl (FrameHom.ext fun a => S.limLift_gen (fun i => (r i).Ω)
    (fun _ _ h a => DFunLike.congr_fun (congrArg Hom.Ω (hr _ _ h)) a) ⟨i, a⟩)

/-- Exercise 9 (ii). -/
theorem hom_lim_le_iff {r r' : Hom E S.lim} : r ≤ r' ↔ ∀ i, r ⨾ S.q i ≤ r' ⨾ S.q i :=
  ⟨fun h i a => h ((S.q i).Ω a), fun h U => lim_hom_le (fun i a => h i a) U⟩

theorem hom_lim_ext {r r' : Hom E S.lim} (h : ∀ i, r ⨾ S.q i = r' ⨾ S.q i) : r = r' :=
  Hom.ext (funext fun x => Subtype.ext (funext fun i => congrFun (congrArg Hom.pt (h i)) x))
    (FrameHom.ext fun U => le_antisymm (hom_lim_le_iff.2 (fun i => (h i).le) U)
      (hom_lim_le_iff.2 (fun i => (h i).ge) U))

/-- Exercise 9 (i): the universal property of the limit. -/
theorem existsUnique_limMap (r : ∀ i, Hom E (S.obj i))
    (hr : ∀ i j (h : i ≤ j), r j ⨾ S.proj h = r i) : ∃! f : Hom E S.lim, ∀ i, f ⨾ S.q i = r i :=
  ⟨limMap r hr, limMap_q r hr, fun _ hf => hom_lim_ext fun i => (hf i).trans (limMap_q r hr i).symm⟩

end Universal

/-- Exercise 9: a limit of locales is a locale. -/
theorem isLocalic_lim (h : ∀ i, (S.obj i).IsLocalic) : S.lim.IsLocalic := by
  have h (i) := isLocalic_iff_bijective.1 (h i)
  rw [isLocalic_iff_bijective]
  constructor
  · intro x y hxy
    refine Subtype.ext (funext fun i => (h i).1 (DFunLike.ext _ _ fun a => propext ?_))
    rw [← S.q_pt i x, ← S.q_pt i y, ← (S.q i).sat_iff, ← (S.q i).sat_iff, hxy]
  · intro φ
    choose x hx using fun i => (h i).2 (φ.comp (S.q i).Ω)
    have hx' {i} (a : (S.obj i).Ω) : (S.obj i).sat (x i) a = φ ((S.q i).Ω a) :=
      DFunLike.congr_fun (hx i) a
    let y : S.lim.pt := ⟨x, fun {i j} hij => (h i).1 (DFunLike.ext _ _ fun a => by
      rw [← propext ((S.proj hij).sat_iff (x j) a), hx', hx']
      exact congrArg φ (DFunLike.congr_fun (congrArg Hom.Ω (S.q_proj hij)) a))⟩
    have h' (g : S.Gen) : S.lim.sat y (S.limGen g) = φ (S.limGen g) :=
      (propext (S.lim_sat_gen y g)).trans (hx' g.2)
    let ψ : FrameHom S.LimFrame Prop := S.lim.sat y
    let φ' : FrameHom S.LimFrame Prop := φ
    exact ⟨y, FrameHom.ext fun U => le_antisymm
      (limFrame_le (φ := ψ) (ψ := φ') (fun g => (h' g).le) U)
      (limFrame_le (φ := φ') (ψ := ψ) (fun g => (h' g).ge) U)⟩

/-- Exercise 9: a countable limit of second countable systems is second countable. -/
theorem isSecondCountable_lim [Countable ι] (h : ∀ i, (S.obj i).IsSecondCountable) :
    S.lim.IsSecondCountable := by
  classical
  choose B hB hB' using h
  let γ : (Σ i, B i) → S.LimFrame := fun g => S.limGen ⟨g.1, g.2.1⟩
  have (i : ι) : Countable (B i) := (hB i).to_subtype
  let C : Set S.LimFrame := Set.range fun T : Finset (Σ i, B i) => T.inf γ
  have hC (T : Finset (Σ i, B i)) : T.inf γ ∈ C := ⟨T, rfl⟩
  suffices H : ∀ U : S.LimFrame, U ≤ sSup {b ∈ C | b ≤ U} from
    ⟨C, Set.countable_range _, fun U => ⟨_, Set.sep_subset _ _, le_antisymm
      (sSup_le fun b hb => hb.2) (H U)⟩⟩
  have hgen (g : S.Gen) : S.limGen g ≤ sSup {b ∈ C | b ≤ S.limGen g} := by
    obtain ⟨T, hT, hg⟩ := hB' g.1 g.2
    have h1 : S.limGen g = sSup (S.limIn g.1 '' T) := by
      rw [← map_sSup, hg]
      rfl
    conv_lhs => rw [h1]
    refine sSup_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have h2 : γ ⟨g.1, b, hT hb⟩ ∈ C := by
      rw [← Finset.inf_singleton (f := γ)]
      exact hC _
    refine le_sSup ⟨h2, ?_⟩
    rw [h1]
    exact le_sSup ⟨b, hb, rfl⟩
  have hinf (T : Finset S.Gen) : T.inf S.limGen ≤ sSup {b ∈ C | b ≤ T.inf S.limGen} := by
    induction T using Finset.induction_on with
    | empty => exact le_sSup ⟨hC ∅, le_rfl⟩
    | insert g T _ ih =>
      rw [Finset.inf_insert]
      refine (inf_le_inf (hgen g) ih).trans ?_
      rw [sSup_inf_sSup]
      refine iSup₂_le ?_
      rintro ⟨_, _⟩ ⟨⟨⟨T1, rfl⟩, h1⟩, ⟨⟨T2, rfl⟩, h2⟩⟩
      have h3 : T1.inf γ ⊓ T2.inf γ ∈ C := by
        rw [← Finset.inf_union]
        exact hC _
      exact le_sSup ⟨h3, inf_le_inf h1 h2⟩
  intro U
  obtain ⟨J, rfl⟩ := S.exists_eq_iSup U
  refine iSup_le fun s => (hinf s.1).trans (sSup_le_sSup fun b hb => ⟨hb.1, hb.2.trans ?_⟩)
  exact le_iSup (fun s : J => s.1.inf S.limGen) s

section Seq

variable {D : ℕ → TopSystem.{u, v}} (p : ∀ n, Hom (D (n + 1)) (D n))

/-- The composites of the maps of a sequence. -/
def seqProj {m n : ℕ} (h : m ≤ n) : Hom (D n) (D m) :=
  Nat.leRec (motive := fun n _ => Hom (D n) (D m)) (Hom.id (D m)) (fun n _ f => p n ⨾ f) h

theorem seqProj_refl (n : ℕ) : seqProj p (le_refl n) = Hom.id (D n) := Nat.leRec_self _ _

theorem seqProj_succ {m n : ℕ} (h : m ≤ n) :
    seqProj p (Nat.le_succ_of_le h) = p n ⨾ seqProj p h := Nat.leRec_succ _ _ h

theorem seqProj_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    seqProj p (h.trans h') = seqProj p h' ⨾ seqProj p h := by
  induction n, h' using Nat.le_induction with
  | base => rw [seqProj_refl]; rfl
  | succ n h' ih => rw [seqProj_succ p h', Hom.andThen_assoc, ← ih, ← seqProj_succ]

theorem seqProj_self_succ (n : ℕ) : seqProj p (Nat.le_succ n) = p n :=
  (seqProj_succ p (le_refl n)).trans (by rw [seqProj_refl]; rfl)

/-- A sequence of continuous maps as an inverse system. -/
def ofSeq : InvSystem.{u, v} ℕ where
  obj := D
  proj := seqProj p
  proj_refl := seqProj_refl p
  proj_trans := seqProj_trans p

theorem seqProj_of_succ {E : TopSystem.{u₁, v₁}} {r : ∀ n, Hom E (D n)}
    (hr : ∀ n, r (n + 1) ⨾ p n = r n) {m n : ℕ} (h : m ≤ n) : r n ⨾ seqProj p h = r m := by
  induction n, h using Nat.le_induction with
  | base => rw [seqProj_refl]; rfl
  | succ n h ih => rw [seqProj_succ p h, ← Hom.andThen_assoc, hr, ih]

/-- Exercise 9: the points of the limit of a sequence are the sequences `(xₙ)` with
`xₙ = pₙ(xₙ₊₁)`. -/
def seqPointEquiv : (ofSeq p).lim.pt ≃ {x : ∀ n, (D n).pt // ∀ n, (p n).pt (x (n + 1)) = x n} where
  toFun x := ⟨x.1, fun n => by
    have := x.2 (Nat.le_succ n)
    rwa [show (ofSeq p).proj (Nat.le_succ n) = p n from seqProj_self_succ p n] at this⟩
  invFun x := ⟨x.1, fun {m n} h => by
    change (seqProj p h).pt (x.1 n) = x.1 m
    induction n, h using Nat.le_induction with
    | base => rw [seqProj_refl]; rfl
    | succ n h ih =>
      rw [seqProj_succ p h]
      exact (congrArg _ (x.2 n)).trans ih⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exercise 9 (i) for sequences. -/
theorem existsUnique_seqLimMap {E : TopSystem.{u₁, v₁}} (r : ∀ n, Hom E (D n))
    (hr : ∀ n, r (n + 1) ⨾ p n = r n) :
    ∃! f : Hom E (ofSeq p).lim, ∀ n, f ⨾ (ofSeq p).q n = r n :=
  existsUnique_limMap (S := ofSeq p) r fun _ _ h => seqProj_of_succ p hr h

end Seq

end InvSystem

end TopologyViaLogic
