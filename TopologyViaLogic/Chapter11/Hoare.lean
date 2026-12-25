module

public import TopologyViaLogic.Chapter11.Smyth

/-!
# Section 11.3: closed sets and the Hoare power domain

`hoare D` is the lower power locale of `D`, presented by generators `◇a` that preserve all joins.
Its points are the refutative assertions `aᶜ`, that is, the elements of `(ΩD)ᵒᵖ`; for spatial `D`
these are the closed sets of points. As in the book the empty closed set is included.
-/

@[expose] public section

open Order

universe u v w u₁ v₁

namespace TopologyViaLogic

section Relations

/-- Preservation of all joins. -/
def PreservesJoins {A : Type v} {B : Type w} [CompleteLattice A] [CompleteLattice B] (f : A → B) :
    Prop := ∀ S : Set A, f (sSup S) = ⨆ a ∈ S, f a

theorem PreservesJoins.monotone {A : Type v} {B : Type w} [CompleteLattice A] [CompleteLattice B]
    {f : A → B} (hf : PreservesJoins f) : Monotone f := fun a b h => by
  have := hf {a, b}
  rw [sSup_pair, sup_eq_right.2 h, iSup_pair] at this
  exact this ▸ le_sup_left

/-- The compatibility function of the refutative assertion `aᶜ`: the observation `b` is compatible
with the guarantee that `a` will never be observed iff `b ≰ a`. -/
def compatible {A : Type v} [Preorder A] (a b : A) : Prop := ¬ b ≤ a

theorem preservesJoins_compatible {A : Type v} [CompleteLattice A] (a : A) :
    PreservesJoins (compatible a) := fun S => propext (by simp [compatible])

/-- Every function `A → 2` preserving all joins is the compatibility function of a unique `a`. The
order is reversed. -/
def compatibleIso (A : Type v) [CompleteLattice A] :
    Aᵒᵈ ≃o {θ : A → Prop // PreservesJoins θ} where
  toFun a := ⟨compatible a.ofDual, preservesJoins_compatible _⟩
  invFun θ := OrderDual.toDual (sSup {b | ¬ θ.1 b})
  left_inv a := by
    change OrderDual.toDual (sSup {b | ¬ ¬ b ≤ a.ofDual}) = a
    simp only [not_not]
    exact congrArg OrderDual.toDual (isLUB_Iic (a := a.ofDual)).sSup_eq
  right_inv θ := by
    refine Subtype.ext (funext fun b => propext ⟨fun h => ?_, fun h hb => ?_⟩)
    · by_contra hb
      exact h (le_sSup hb)
    · have := θ.2.monotone (show b ≤ sSup {b | ¬ θ.1 b} from hb) h
      rw [θ.2] at this
      simp at this
  map_rel_iff' {a b} := by
    change (∀ c, compatible a.ofDual c → compatible b.ofDual c) ↔ b.ofDual ≤ a.ofDual
    refine ⟨fun h => ?_, fun h c hc hcb => hc (hcb.trans h)⟩
    by_contra hab
    exact h b.ofDual hab le_rfl

/-- Definition 11.3.1: the relations of the lower power locale. -/
inductive HoareRel (A : Type v) [Frame A] : FreeFrame A → FreeFrame A → Prop
  | mono (a b : A) (h : a ≤ b) : HoareRel A (.of a) (.of b)
  | sSup (S : Set A) : HoareRel A (.of (sSup S)) (⨆ a ∈ S, .of a)

theorem validates_hoareRel_iff {A : Type v} {B : Type w} [Frame A] [Frame B] {f : A → B} :
    Validates (HoareRel A) f ↔ PreservesJoins f := by
  constructor
  · intro h S
    have mono {a b : A} (hab : a ≤ b) : f a ≤ f b := by simpa using h _ _ (.mono a b hab)
    refine le_antisymm ?_ (iSup₂_le fun a ha => mono (le_sSup ha))
    simpa [map_iSup] using h _ _ (.sSup S)
  · rintro h _ _ (⟨a, b, hab⟩ | ⟨S⟩)
    · simpa using h.monotone hab
    · simp [map_iSup, h S]

/-- The relations of Theorem 11.3.2, on a lattice `K`: finite joins are preserved. -/
inductive JoinRel (K : Type v) [Lattice K] [BoundedOrder K] : FreeFrame K → FreeFrame K → Prop
  | bot : JoinRel K (.of ⊥) ⊥
  | mono (a b : K) (h : a ≤ b) : JoinRel K (.of a) (.of b)
  | sup (a b : K) : JoinRel K (.of (a ⊔ b)) (.of a ⊔ .of b)

theorem isCoherentRel_joinRel {K : Type v} [Lattice K] [BoundedOrder K] :
    IsCoherentRel (JoinRel K) := by
  rintro _ _ (_ | _ | _)
  exacts [⟨.of _, .bot⟩, ⟨.of _, .of _⟩, ⟨.of _, .sup (.of _) (.of _)⟩]

end Relations

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

section Closed

/-- For a spatial system the refutative assertions are the closed sets of points: `aᶜ` corresponds
to the set of points not in `a`. -/
noncomputable def IsSpatial.closedIso (hD : D.IsSpatial) :
    D.Ωᵒᵈ ≃o {C : Set D.pt // IsClosed C} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun a => (⟨(D.extent a.ofDual)ᶜ, (isOpen_extent _).isClosed_compl⟩ :
      {C : Set D.pt // IsClosed C})) fun a b => by
        change (D.extent a.ofDual)ᶜ ⊆ (D.extent b.ofDual)ᶜ ↔ b.ofDual ≤ a.ofDual
        rw [Set.compl_subset_compl]
        exact ⟨fun h => hD.le_of_forall_sat h, fun h _ => sat_mono h⟩) fun ⟨C, hC⟩ => by
      obtain ⟨a, ha⟩ := hC.isOpen_compl
      refine ⟨OrderDual.toDual a, Subtype.ext ?_⟩
      change (D.extent a)ᶜ = C
      rw [ha, compl_compl]

theorem IsSpatial.mem_closedIso {hD : D.IsSpatial} {a : D.Ωᵒᵈ} {x : D.pt} :
    x ∈ (hD.closedIso a).1 ↔ ¬ D.sat x a.ofDual := Iff.rfl

/-- Compatibility spatially: some point of `b` is not in `a`. -/
theorem IsSpatial.compatible_iff (hD : D.IsSpatial) {a b : D.Ω} :
    compatible a b ↔ ((hD.closedIso (OrderDual.toDual a)).1 ∩ D.extent b).Nonempty := by
  rw [compatible, ← not_iff_not, not_not, Set.not_nonempty_iff_eq_empty]
  constructor
  · intro h
    ext x
    exact ⟨fun hx => hx.1 (sat_mono h hx.2), False.elim⟩
  · refine fun h => hD.le_of_forall_sat fun x hx => ?_
    by_contra hxa
    exact (h ▸ (⟨hxa, hx⟩ : x ∈ (hD.closedIso (OrderDual.toDual a)).1 ∩ D.extent b) :
      x ∈ (∅ : Set D.pt))

end Closed

/-- Definition 11.3.1: the Hoare, or lower, power locale. -/
def hoare (D : TopSystem.{u, v}) : TopSystem.{v, v} := ofFrame (Fr (HoareRel D.Ω))

/-- The generator `◇a` of the lower power locale. -/
def hoareDia (a : D.Ω) : (hoare D).Ω := Fr.of (HoareRel D.Ω) a

theorem isLocalic_hoare : (hoare D).IsLocalic := isLocalic_ofFrame _

theorem preservesJoins_hoareDia : PreservesJoins (hoareDia (D := D)) :=
  validates_hoareRel_iff.1 (Fr.validates_of (R := HoareRel D.Ω))

/-- The points of the lower power locale are the functions `ΩD → 2` preserving all joins. -/
def hoarePtIsoFun (D : TopSystem.{u, v}) :
    (hoare D).pt ≃o {θ : D.Ω → Prop // PreservesJoins θ} where
  toFun x := ⟨fun a => (hoare D).sat x (hoareDia a), validates_hoareRel_iff.1 (validates_sat x)⟩
  invFun θ := ptOfModel θ.1 (validates_hoareRel_iff.2 θ.2)
  left_inv _ := pt_presented_ext fun _ => sat_ptOfModel
  right_inv θ := Subtype.ext (funext fun _ => propext (sat_ptOfModel (R := HoareRel D.Ω)
    (h := validates_hoareRel_iff.2 θ.2)))
  map_rel_iff' := (spec_presented_iff (R := HoareRel D.Ω)).symm

/-- The points of the lower power locale form a copy of `(ΩD)ᵒᵖ`. -/
def hoarePtIso (D : TopSystem.{u, v}) : (hoare D).pt ≃o D.Ωᵒᵈ :=
  (hoarePtIsoFun D).trans (compatibleIso D.Ω).symm

/-- The point `aᶜ` satisfies `◇b` iff `b ≰ a`. -/
@[simp] theorem sat_hoarePtIso_symm {a : D.Ωᵒᵈ} {b : D.Ω} :
    (hoare D).sat ((hoarePtIso D).symm a) (hoareDia b) ↔ ¬ b ≤ a.ofDual :=
  sat_ptOfModel (R := HoareRel D.Ω)
    (h := validates_hoareRel_iff.2 (preservesJoins_compatible a.ofDual))

theorem sat_hoareDia {x : (hoare D).pt} {b : D.Ω} :
    (hoare D).sat x (hoareDia b) ↔ ¬ b ≤ (hoarePtIso D x).ofDual := by
  conv_lhs => rw [← (hoarePtIso D).symm_apply_apply x]
  exact sat_hoarePtIso_symm

section Coherent

variable [IsCoherentFrame D.Ω]

variable (D) in
/-- Theorem 11.3.2: for spectral `D` it suffices to use the generators `◇a` for compact `a`, with
the relations for finite joins. -/
theorem isPresentedBy_hoare :
    IsPresentedBy (JoinRel (Compacts D.Ω)) fun k : Compacts D.Ω => hoareDia (D := D) k.1 := by
  have hd := preservesJoins_hoareDia (D := D)
  refine isPresentedBy_of_points (D := hoare D) isCoherentRel_joinRel ?_ ?_ ?_
  · rintro _ _ (_ | ⟨a, b, h⟩ | ⟨a, b⟩)
    · rw [FreeFrame.lift_of, map_bot]
      have := hd ∅
      rw [sSup_empty] at this
      exact this.trans_le (by simp)
    · rw [FreeFrame.lift_of, FreeFrame.lift_of]
      exact hd.monotone h
    · rw [map_sup, FreeFrame.lift_of, FreeFrame.lift_of, FreeFrame.lift_of]
      have := hd {a.1, b.1}
      rw [sSup_pair, iSup_pair] at this
      exact this.le
  · intro φ hφ
    have bot : ¬ φ ⊥ := by
      have := hφ _ _ .bot
      rw [map_bot, FreeFrame.lift_of] at this
      exact this
    have mono {a b : Compacts D.Ω} (h : a ≤ b) (ha : φ a) : φ b := by
      have := hφ _ _ (.mono a b h)
      rw [FreeFrame.lift_of, FreeFrame.lift_of] at this
      exact this ha
    have sup (a b : Compacts D.Ω) (h : φ (a ⊔ b)) : φ a ∨ φ b := by
      have := hφ _ _ (.sup a b)
      rw [map_sup, FreeFrame.lift_of, FreeFrame.lift_of, FreeFrame.lift_of] at this
      exact this h
    let I : Set D.Ω := Subtype.val '' {k : Compacts D.Ω | ¬ φ k}
    refine ⟨(hoarePtIso D).symm (OrderDual.toDual (sSup I)), fun k => sat_hoarePtIso_symm.trans ?_⟩
    rw [not_iff_comm]
    refine ⟨fun h => le_sSup ⟨k, h, rfl⟩, fun h => ?_⟩
    obtain ⟨_, ⟨l, hl, rfl⟩, hkl⟩ := (isCompactElement_iff_le_of_directed_sSup_le k.1).1 k.2 I
      ⟨_, ⊥, bot, rfl⟩ (by
        rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
        exact ⟨_, ⟨l ⊔ m, fun h => (sup l m h).elim hl hm, rfl⟩, le_sup_left (a := l),
          le_sup_right (b := m)⟩) h
    exact fun hk => hl (mono hkl hk)
  · refine exists_eq_sSup_of_generators (γ := hoareDia (D := D))
      (isPresentedBy_of (HoareRel D.Ω)).eq_sSup fun a => ?_
    refine ⟨{T | ∃ k : Compacts D.Ω, k.1 ≤ a ∧ T = {k}}, ?_⟩
    conv_lhs => rw [← IsCoherentFrame.sSup_compactsBelow a, hd]
    apply le_antisymm
    · refine iSup₂_le fun k hk => le_sSup ⟨{⟨k, hk.1⟩}, ⟨_, hk.2, rfl⟩, ?_⟩
      simp
    · refine sSup_le ?_
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      simpa using le_iSup₂ (f := fun (k : D.Ω) (_ : k ∈ compactsBelow a) => hoareDia (D := D) k)
        k.1 ⟨k.2, hk⟩

end Coherent

section Algebraic

variable (hD : D.IsSpectralAlgebraic)

/-- The point `↓F` of the lower power locale, for a finite set `F` of compact points of `D`. The
corresponding refutative assertion is `aᶜ`, where `a` is the greatest open that contains no element
of `F`. -/
def hoareFin (F : LowerFin (Compacts D.pt)) : (hoare D).pt :=
  (hoarePtIso D).symm (OrderDual.toDual (sSup {a : D.Ω | ∀ k ∈ F.set, ¬ D.sat k.1 a}))

/-- `↓F` meets `b` iff `F` meets `b`. -/
theorem sat_hoareFin {F : LowerFin (Compacts D.pt)} {b : D.Ω} :
    (hoare D).sat (hoareFin F) (hoareDia b) ↔ ∃ k ∈ F.set, D.sat k.1 b := by
  refine sat_hoarePtIso_symm.trans ⟨fun h => ?_, fun ⟨k, hk, hkb⟩ h => ?_⟩
  · by_contra! h'
    exact h (le_sSup h')
  · obtain ⟨a, ha, hka⟩ := (sat_sSup _).1 (sat_mono h hkb)
    exact ha k hk hka

/-- `F` generates the closed set `↓F`. -/
theorem IsSpectralAlgebraic.closedIso_hoareFin (F : LowerFin (Compacts D.pt)) :
    (hD.toIsSpectral.isSpatial.closedIso (hoarePtIso D (hoareFin F))).1 =
      lowerClosure (Subtype.val '' (F.set : Set (Compacts D.pt))) := by
  ext x
  refine IsSpatial.mem_closedIso.trans ?_
  rw [hoareFin, OrderIso.apply_symm_apply, OrderDual.ofDual_toDual, sat_sSup]
  constructor
  · intro h
    by_contra hx
    refine h ⟨sSup {p | ∃ l, l.1 ≤ x ∧ (∀ k ∈ F.set, ¬ l.1 ≤ k.1) ∧ hD.cop l = p}, ?_, ?_⟩
    · intro k hk hks
      obtain ⟨_, ⟨l, _, hl, rfl⟩, hkl⟩ := (sat_sSup _).1 hks
      exact hl k hk (hD.sat_cop.1 hkl)
    · by_contra hx'
      have hle (l : Compacts D.pt) (hl : l.1 ≤ x) : ∃ k ∈ F.set, l.1 ≤ k.1 := by
        by_contra! hl'
        exact hx' ((sat_sSup _).2 ⟨_, ⟨l, hl, hl', rfl⟩, hD.sat_cop.2 hl⟩)
      -- a single element of `F` is above all compact points below `x`
      have hA := hD.isAlgebraicDcpo_pt
      have : ∃ k ∈ F.set, ∀ l : Compacts D.pt, l.1 ≤ x → l.1 ≤ k.1 := by
        by_contra! hne
        choose! l h1 h2 using hne
        obtain ⟨m, hm, hm'⟩ := (hA.directed x).exists_forall_finset (hA.nonempty x) F.set
          (P := fun k m => (l k).1 ≤ m) (fun _ _ _ h h' => le_trans h' h)
          fun k hk => ⟨_, ⟨(l k).2, h1 k hk⟩, le_rfl⟩
        obtain ⟨k, hk, hmk⟩ := hle ⟨m, hm.1⟩ hm.2
        exact h2 k hk (le_trans (hm' k hk) hmk)
      obtain ⟨k, hk, h'⟩ := this
      exact hx ⟨k.1, ⟨k, hk, rfl⟩, hA.le_iff.2 fun l hl hlx => h' ⟨l, hl⟩ hlx⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, hxk⟩ ⟨a, ha, hxa⟩
    exact ha k hk (hxk a hxa)

/-- The quasicoprime of `F`: `⋀ {◇↑k : k ∈ F}`. -/
theorem IsSpectralAlgebraic.hoareFin_spec_iff {F : LowerFin (Compacts D.pt)} {y : (hoare D).pt} :
    (hoare D).Spec (hoareFin F) y ↔ ∀ k ∈ F.set, (hoare D).sat y (hoareDia (hD.cop k)) := by
  refine (spec_presented_iff (R := HoareRel D.Ω)).trans ⟨fun h k hk => ?_, fun h b hb => ?_⟩
  · exact h _ (sat_hoareFin.2 ⟨k, hk, hD.cop_le_iff.1 le_rfl⟩)
  · obtain ⟨k, hk, hkb⟩ := sat_hoareFin.1 hb
    exact sat_mono (preservesJoins_hoareDia.monotone (hD.cop_le_iff.2 hkb)) (h k hk)

include hD

theorem IsSpectralAlgebraic.hoare_quasicoprimes [IsCoherentFrame D.Ω] :
    (hoare D).IsScottDomain ∧ ∀ p : (hoare D).Ω, IsCompletelyCoprime p ↔
      ∃ Q ∈ Set.range fun F : Finset (Compacts D.pt) => F.map ⟨hD.copK, fun _ _ h =>
        hD.cop_injective (congrArg Subtype.val h)⟩,
        (Q.inf fun k : Compacts D.Ω => hoareDia (D := D) k.1) = p := by
  classical
  have hd := preservesJoins_hoareDia (D := D)
  have hF (F : Finset (Compacts D.pt)) {y : (hoare D).pt} : (hoare D).sat y ((F.map ⟨hD.copK,
      fun _ _ h => hD.cop_injective (congrArg Subtype.val h)⟩).inf fun k => hoareDia k.1) ↔
      ∀ k ∈ F, (hoare D).sat y (hoareDia (hD.cop k)) := by
    rw [Finset.inf_map]
    exact sat_inf_iff
  refine isLocalic_hoare.quasicoprimes_scott (isPresentedBy_hoare D) isCoherentRel_joinRel _
    ?_ ?_ ?_
  · rintro _ ⟨F, rfl⟩
    exact ⟨hoareFin ⟨F⟩, fun y => (hF F).trans (hD.hoareFin_spec_iff (F := ⟨F⟩)).symm⟩
  · intro a
    obtain ⟨F, rfl⟩ := hD.exists_upFin a
    refine ⟨{Q | ∃ k ∈ F, Q = {hD.copK k}}, ?_, ?_⟩
    · rintro _ ⟨k, _, rfl⟩
      exact ⟨{k}, rfl⟩
    · have : (hD.upFin F).1 = sSup (hD.cop '' F) := by
        rw [IsSpectralAlgebraic.upFin, Compacts.val_finsetSup, Finset.sup_eq_sSup_image]
      rw [this, hd]
      apply le_antisymm
      · refine iSup₂_le ?_
        rintro _ ⟨k, hk, rfl⟩
        exact le_sSup ⟨_, ⟨k, hk, rfl⟩, Finset.inf_singleton⟩
      · refine sSup_le ?_
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        change ({hD.copK k} : Finset _).inf _ ≤ _
        rw [Finset.inf_singleton]
        exact le_iSup₂ (f := fun (a : D.Ω) (_ : a ∈ hD.cop '' F) => hoareDia (D := D) a) _
          ⟨k, hk, rfl⟩
  · intro ℱ hℱ
    left
    choose! G hG using hℱ
    refine ⟨_, ⟨ℱ.biUnion G, rfl⟩, ?_⟩
    rw [Finset.inf_map, Finset.inf_biUnion]
    refine Finset.inf_congr rfl fun Q hQ => ?_
    conv_lhs => rw [← hG Q hQ]
    rw [Finset.inf_map]

/-- Theorem 11.3.2: the lower power locale of a spectral algebraic locale is a Scott domain. -/
theorem IsSpectralAlgebraic.isScottDomain_hoare : (hoare D).IsScottDomain :=
  have := hD.coherent
  hD.hoare_quasicoprimes.1

/-- Theorem 11.3.2: the compact coprime opens are the finite meets of generators `◇p` with `p`
coprime. -/
theorem IsSpectralAlgebraic.isCompletelyCoprime_hoare_iff {p : (hoare D).Ω} :
    IsCompletelyCoprime p ↔ ∃ P : Finset D.Ω, (∀ q ∈ P, IsCompletelyCoprime q) ∧
      P.inf hoareDia = p := by
  classical
  have := hD.coherent
  rw [hD.hoare_quasicoprimes.2]
  constructor
  · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
    refine ⟨F.image hD.cop, Finset.forall_mem_image.2 fun k _ => hD.isCompletelyCoprime_cop k, ?_⟩
    rw [Finset.inf_map, Finset.inf_image]
    rfl
  · rintro ⟨P, hP, rfl⟩
    choose κ hκ using fun p : P => hD.exists_cop (hP p.1 p.2)
    refine ⟨_, ⟨P.attach.image κ, rfl⟩, ?_⟩
    rw [Finset.inf_map, Finset.inf_image]
    refine Eq.trans (Finset.inf_congr rfl fun p _ => ?_) (Finset.inf_attach P hoareDia)
    exact congrArg hoareDia (hκ p)

/-- The coprime opens, indexed by the finite sets of compact points. -/
theorem IsSpectralAlgebraic.isCompletelyCoprime_hoare_iff_exists {p : (hoare D).Ω} :
    IsCompletelyCoprime p ↔ ∃ F : LowerFin (Compacts D.pt),
      (F.set.inf fun k => hoareDia (hD.cop k)) = p := by
  have := hD.coherent
  rw [hD.hoare_quasicoprimes.2]
  constructor
  · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
    refine ⟨⟨F⟩, ?_⟩
    rw [Finset.inf_map]
    rfl
  · rintro ⟨F, rfl⟩
    refine ⟨_, ⟨F.set, rfl⟩, ?_⟩
    rw [Finset.inf_map]
    rfl

/-- The compact points of `P_H D` are the closed sets `↓F`. -/
theorem IsSpectralAlgebraic.isCompactElement_hoare_iff (x : (hoare D).pt) :
    IsCompactElement x ↔ ∃ F, hoareFin F = x :=
  hD.isScottDomain_hoare.toIsSpectralAlgebraic.isCompactElement_iff_of_coprimes
    (fun _ _ => sat_inf_iff.trans hD.hoareFin_spec_iff.symm)
    fun _ => hD.isCompletelyCoprime_hoare_iff_exists

theorem IsSpectralAlgebraic.hoareFin_le_iff (F G : LowerFin (Compacts D.pt)) :
    (hoareFin F : (hoare D).pt) ≤ hoareFin G ↔ F ≤ G :=
  hD.hoareFin_spec_iff.trans (forall₂_congr fun _ _ =>
    sat_hoareFin.trans (exists_congr fun _ => and_congr_right fun _ => hD.sat_cop))

/-- Proposition 11.3.4: the points of `P_H D` are the ideals of the set of finite sets of compact
points of `D`, preordered by the lower preorder. -/
noncomputable def IsSpectralAlgebraic.hoareFinIso :
    (hoare D).pt ≃o Ideal (LowerFin (Compacts D.pt)) :=
  letI := (isLocalic_hoare (D := D)).specPartialOrder
  idealIsoOfCompacts hD.isScottDomain_hoare.toIsSpectralAlgebraic.isAlgebraicDcpo_pt hoareFin
    hD.hoareFin_le_iff hD.isCompactElement_hoare_iff

/-- The compact points are the equivalence classes of finite sets. -/
noncomputable def IsSpectralAlgebraic.hoareCompactsIso :
    Antisymmetrization (LowerFin (Compacts D.pt)) (· ≤ ·) ≃o Compacts (hoare D).pt :=
  letI := (isLocalic_hoare (D := D)).specPartialOrder
  quotientIsoCompacts hoareFin hD.hoareFin_le_iff hD.isCompactElement_hoare_iff

/-- Proposition 11.3.3, the distributive law of `(ΩD)ᵒᵖ`: binary joins of opens distribute over
arbitrary meets. For closed sets this says `F ∩ Cl(⋃ S) = Cl(⋃ {F ∩ G : G ∈ S})`. -/
theorem IsSpectralAlgebraic.sup_sInf_eq (a : D.Ω) (S : Set D.Ω) :
    a ⊔ sInf S = ⨅ b ∈ S, a ⊔ b := by
  refine le_antisymm (le_iInf₂ fun b hb => sup_le_sup_left (sInf_le hb) a) ?_
  conv_lhs => rw [← hD.sSup_coprimes (⨅ b ∈ S, a ⊔ b)]
  refine sSup_le fun p ⟨hp, hle⟩ => ?_
  by_cases hpa : p ≤ a
  · exact hpa.trans le_sup_left
  · refine le_sup_of_le_right (le_sInf fun b hb => ?_)
    exact ((isCoprimeElem_iff.1 hp.coprime).2 a b (hle.trans (iInf₂_le b hb))).resolve_left hpa

/-- Proposition 11.3.3: `(ΩD)ᵒᵖ`, and hence `pt P_H D`, is a frame. -/
@[instance_reducible]
def IsSpectralAlgebraic.dualFrame : Order.Frame D.Ωᵒᵈ :=
  .ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a S => (hD.sup_sInf_eq a.ofDual (OrderDual.toDual ⁻¹' S)).ge }

end Algebraic

end TopSystem

end TopologyViaLogic
