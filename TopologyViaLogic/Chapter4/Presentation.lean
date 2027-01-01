module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Nucleus
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal
public import TopologyViaLogic.Chapter4.Coverage

/-!
# Section 4.4: frames presented by generators and relations

`FreeFrame G` is the free frame on `G`, realized as sets of finite meets of generators.
`Fr R` is the book's `Fr⟨G | R⟩`: the quotient of `FreeFrame G` by the least nucleus forcing
the relations. A relation `R a b` stands for `a ≤ b`; `SymmRel R` turns a set of pairs into a
set of equations.

The book proves Theorem 4.4.3 through coverages. We take the quotient as the definition and
show in `isPresentedBy_cIdeal` that the `C`-ideals of Theorem 4.4.2 have the expected presentation.
-/

@[expose] public section

open Order

universe u v w

namespace TopologyViaLogic

/-- The free frame on `G`: lower sets in the free semilattice `(Finset G)ᵒᵈ`. -/
def FreeFrame (G : Type u) : Type u := LowerSet (Finset G)ᵒᵈ

namespace FreeFrame

variable {G : Type u} {B : Type v} [Frame B]

instance : Frame (FreeFrame G) := inferInstanceAs (Frame (LowerSet (Finset G)ᵒᵈ))

/-- The underlying lower set. -/
def toLowerSet (a : FreeFrame G) : LowerSet (Finset G)ᵒᵈ := a

/-- A generator, as an element of the free frame. -/
def of (g : G) : FreeFrame G := LowerSet.Iic (OrderDual.toDual {g})

/-- The finite meet of a set of generators. -/
def ofFinset (s : Finset G) : FreeFrame G := LowerSet.Iic (OrderDual.toDual s)

theorem ofFinset_eq_inf (s : Finset G) : ofFinset s = s.inf of := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact top_le_iff.1 fun t _ => Finset.empty_subset (OrderDual.ofDual t)
  | insert g s _ ih =>
    rw [Finset.inf_insert, ← ih]
    refine LowerSet.ext (Set.ext fun t => ?_)
    change insert g s ⊆ OrderDual.ofDual t ↔ {g} ⊆ OrderDual.ofDual t ∧ s ⊆ OrderDual.ofDual t
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]

/-- Every element of the free frame is a join of finite meets of generators. -/
theorem eq_iSup (a : FreeFrame G) :
    a = ⨆ s : {s : Finset G // OrderDual.toDual s ∈ a.toLowerSet},
      s.1.inf of := by
  simp only [← ofFinset_eq_inf]
  apply le_antisymm
  · intro t ht
    exact (le_iSup (fun s : {s : Finset G // OrderDual.toDual s ∈
      a.toLowerSet} => ofFinset s.1) ⟨OrderDual.ofDual t, ht⟩) (le_refl t)
  · exact iSup_le fun s t ht => LowerSet.lower a.toLowerSet ht s.2

/-- The universal property of the free frame: extension of a function on generators. -/
def lift (φ : G → B) : FrameHom (FreeFrame G) B where
  toFun a := ⨆ s : {s : Finset G // OrderDual.toDual s ∈ a.toLowerSet},
    s.1.inf φ
  map_top' := top_le_iff.1 (le_iSup_of_le ⟨∅, trivial⟩ le_rfl)
  map_inf' a b := by
    classical
    apply le_antisymm
    · exact iSup_le fun s => le_inf (le_iSup_of_le ⟨s.1, s.2.1⟩ le_rfl)
        (le_iSup_of_le ⟨s.1, s.2.2⟩ le_rfl)
    · rw [iSup_inf_iSup]
      refine iSup_le fun p => le_iSup_of_le ⟨p.1.1 ∪ p.2.1, ?_, ?_⟩ Finset.inf_union.ge
      · exact LowerSet.lower a.toLowerSet
          (OrderDual.toDual_le_toDual.2 Finset.subset_union_left) p.1.2
      · exact LowerSet.lower b.toLowerSet
          (OrderDual.toDual_le_toDual.2 Finset.subset_union_right) p.2.2
  map_sSup' T := by
    apply le_antisymm
    · refine iSup_le fun s => ?_
      obtain ⟨a, ha, hs⟩ := LowerSet.mem_sSup_iff.1 s.2
      exact le_trans (le_iSup_of_le ⟨s.1, hs⟩ le_rfl) (le_sSup (Set.mem_image_of_mem _ ha))
    · refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact iSup_le fun s => le_iSup_of_le ⟨s.1, LowerSet.mem_sSup_iff.2 ⟨a, ha, s.2⟩⟩ le_rfl

@[simp] theorem lift_of (φ : G → B) (g : G) : lift φ (of g) = φ g := by
  apply le_antisymm
  · exact iSup_le fun s => Finset.inf_le (Finset.singleton_subset_iff.1 s.2)
  · exact le_iSup_of_le ⟨{g}, LowerSet.mem_Iic_iff.2 le_rfl⟩ (by simp)

@[ext] theorem hom_ext {h k : FrameHom (FreeFrame G) B} (H : ∀ g, h (of g) = k (of g)) :
    h = k := by
  refine FrameHom.ext fun a => ?_
  have : (h ∘ of : G → B) = k ∘ of := funext H
  rw [eq_iSup a]
  simp only [map_iSup, map_finset_inf, this]

theorem lift_comp {A : Type w} [Frame A] (f : FrameHom B A) (γ : G → B) (a : FreeFrame G) :
    lift (f ∘ γ) a = f (lift γ a) :=
  DFunLike.congr_fun (hom_ext (h := lift (f ∘ γ)) (k := f.comp (lift γ)) fun g => by
    rw [FrameHom.comp_apply, lift_of, lift_of]; rfl) a

theorem lift_eq_sSup {A : Type v} [Frame A] (γ : G → A) (c : FreeFrame G) :
    ∃ 𝒮 : Set (Finset G), lift γ c = sSup ((fun T => T.inf γ) '' 𝒮) :=
  ⟨{s | OrderDual.toDual s ∈ c.toLowerSet}, by
    rw [sSup_image, iSup_subtype']
    rfl⟩

end FreeFrame

section Kernel

variable {A : Type u} [Frame A] {B : Type v} [Frame B]

/-- The nucleus on `A` induced by a frame homomorphism out of `A`. -/
def kerNucleus (f : FrameHom A B) : Nucleus A where
  toFun a := sSup {x | f x ≤ f a}
  map_inf' a b := by
    apply le_antisymm
    · exact le_inf (sSup_le_sSup fun x hx => le_trans hx (by simp [map_inf]))
        (sSup_le_sSup fun x hx => le_trans hx (by simp [map_inf]))
    · rw [sSup_inf_sSup]
      refine iSup₂_le fun p hp => le_sSup ?_
      have h1 : f p.1 ≤ f a := hp.1
      have h2 : f p.2 ≤ f b := hp.2
      simpa [map_inf] using And.intro (inf_le_left.trans h1) (inf_le_right.trans h2)
  idempotent' a := sSup_le_sSup fun x hx => le_trans hx (by
    rw [map_sSup]; exact sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hy))
  le_apply' a := le_sSup (le_refl (f a))

theorem map_kerNucleus (f : FrameHom A B) (a : A) : f (kerNucleus f a) = f a := by
  apply le_antisymm
  · change f (sSup _) ≤ _
    rw [map_sSup]; exact sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  · exact OrderHomClass.mono f (kerNucleus f).le_apply

/-- The least nucleus forcing `a ≤ b` whenever `R a b`. -/
def relNucleus (R : A → A → Prop) : Nucleus A := sInf {n | ∀ a b, R a b → a ≤ n b}

theorem le_relNucleus {R : A → A → Prop} {a b : A} (h : R a b) : a ≤ relNucleus R b := by
  rw [relNucleus, Nucleus.sInf_apply]
  exact le_iInf₂ fun n hn => hn a b h

theorem map_relNucleus {R : A → A → Prop} {f : FrameHom A B} (h : ∀ a b, R a b → f a ≤ f b)
    (a : A) : f (relNucleus R a) = f a := by
  have hle : relNucleus R ≤ kerNucleus f := sInf_le fun a b r => le_sSup (h a b r)
  exact le_antisymm ((OrderHomClass.mono f (hle a)).trans (map_kerNucleus f a).le)
    (OrderHomClass.mono f (relNucleus R).le_apply)

theorem le_kerNucleus_iff {f : FrameHom A B} {a b : A} : a ≤ kerNucleus f b ↔ f a ≤ f b :=
  ⟨fun h => (OrderHomClass.mono f h).trans (map_kerNucleus f b).le, fun h => le_sSup h⟩

/-- The nucleus of `f` takes `a` to the join of its congruence class. -/
theorem kerNucleus_apply (f : FrameHom A B) (a : A) : kerNucleus f a = sSup {x | f x = f a} :=
  le_antisymm (le_sSup (map_kerNucleus f a)) (sSup_le_sSup fun _ hx => le_of_eq hx)

end Kernel

variable {G : Type u} {B : Type v} [Frame B] {R : FreeFrame G → FreeFrame G → Prop}

/-- Theorem 4.4.3. `Fr R` is the frame `Fr⟨G | R⟩` presented by the generators `G` subject to
`a ≤ b` whenever `R a b`. -/
def Fr (R : FreeFrame G → FreeFrame G → Prop) : Type u := Set.range (relNucleus R)

/-- `φ` validates the relations: it is a model of the presentation (Definition 4.3.3). -/
def Validates (R : FreeFrame G → FreeFrame G → Prop) (φ : G → B) : Prop :=
  ∀ a b, R a b → FreeFrame.lift φ a ≤ FreeFrame.lift φ b

/-- Read a set of pairs as equations rather than inequations. -/
def SymmRel (R : FreeFrame G → FreeFrame G → Prop) (a b : FreeFrame G) : Prop := R a b ∨ R b a

theorem validates_symmRel_iff {φ : G → B} : Validates (SymmRel R) φ ↔
    ∀ a b, R a b → FreeFrame.lift φ a = FreeFrame.lift φ b :=
  ⟨fun h a b r => le_antisymm (h a b (.inl r)) (h b a (.inr r)),
    fun h a b r => r.elim (fun r => (h a b r).le) fun r => (h b a r).ge⟩

namespace Fr

instance : Frame (Fr R) := inferInstanceAs (Frame (Set.range (relNucleus R)))

/-- The quotient homomorphism from the free frame. -/
def mk (R : FreeFrame G → FreeFrame G → Prop) : FrameHom (FreeFrame G) (Fr R) :=
  (relNucleus R).restrict

theorem mk_surjective : Function.Surjective (mk R) := by
  rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩

theorem mk_le_mk_iff {a b : FreeFrame G} : mk R a ≤ mk R b ↔ a ≤ relNucleus R b :=
  (relNucleus R).giRestrict.gc a (mk R b)

/-- A generator, as an element of the presented frame. -/
def of (R : FreeFrame G → FreeFrame G → Prop) (g : G) : Fr R := mk R (FreeFrame.of g)

theorem lift_of_eq_mk : FreeFrame.lift (of R) = mk R :=
  FreeFrame.hom_ext fun g => FreeFrame.lift_of _ g

/-- The generators validate the relations. -/
theorem validates_of : Validates R (of R) := fun a b h => by
  rw [lift_of_eq_mk]; exact mk_le_mk_iff.2 (le_relNucleus h)

/-- The frame homomorphism induced by a function on generators that validates the relations. -/
def lift (φ : G → B) (h : Validates R φ) : FrameHom (Fr R) B where
  toFun x := FreeFrame.lift φ x.1
  map_top' := by
    rw [← map_top (mk R)]
    exact (map_relNucleus h _).trans (map_top _)
  map_inf' x y := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    rw [← map_inf (mk R)]
    exact (map_relNucleus h _).trans ((map_inf _ a b).trans
      (congrArg₂ _ (map_relNucleus h a) (map_relNucleus h b)).symm)
  map_sSup' T := by
    have hT : T = mk R '' (mk R ⁻¹' T) := (Set.image_preimage_eq T mk_surjective).symm
    rw [hT, ← map_sSup (mk R), Set.image_image]
    refine (map_relNucleus h _).trans ((map_sSup _ _).trans (congrArg sSup ?_))
    exact Set.image_congr fun a _ => (map_relNucleus h a).symm

@[simp] theorem lift_mk (φ : G → B) (h : Validates R φ) (a : FreeFrame G) :
    lift φ h (mk R a) = FreeFrame.lift φ a := map_relNucleus h a

@[simp] theorem lift_of (φ : G → B) (h : Validates R φ) (g : G) : lift φ h (of R g) = φ g :=
  (lift_mk φ h _).trans (FreeFrame.lift_of φ g)

@[ext] theorem hom_ext {h k : FrameHom (Fr R) B} (H : ∀ g, h (of R g) = k (of R g)) : h = k := by
  have : h.comp (mk R) = k.comp (mk R) := FreeFrame.hom_ext H
  refine FrameHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact DFunLike.congr_fun this a

/-- Theorem 4.4.3. The universal property (Definition 4.3.4) of the presented frame. -/
theorem existsUnique_lift (φ : G → B) (h : Validates R φ) :
    ∃! f : FrameHom (Fr R) B, ∀ g, f (of R g) = φ g :=
  ⟨lift φ h, lift_of φ h, fun _ hf => hom_ext fun g => (hf g).trans (lift_of φ h g).symm⟩

theorem comp_lift_of (f : FrameHom (Fr R) B) (a : FreeFrame G) :
    FreeFrame.lift (fun g => f (of R g)) a = f (mk R a) :=
  DFunLike.congr_fun
    (FreeFrame.hom_ext (k := f.comp (mk R)) fun g => FreeFrame.lift_of _ g) a

/-- Frame homomorphisms out of `Fr⟨G | R⟩` are the functions on `G` validating `R`. With
`B = Prop` this describes the points of the corresponding locale, as in the remark after
Proposition 5.4.7. -/
def homEquiv (R : FreeFrame G → FreeFrame G → Prop) (B : Type v) [Frame B] :
    FrameHom (Fr R) B ≃ {φ : G → B // Validates R φ} where
  toFun f := ⟨fun g => f (of R g), fun a b h => by
    rw [comp_lift_of, comp_lift_of]
    exact OrderHomClass.mono f (mk_le_mk_iff.2 (le_relNucleus h))⟩
  invFun φ := lift φ.1 φ.2
  left_inv f := hom_ext fun g => lift_of _ _ g
  right_inv φ := Subtype.ext (funext fun g => lift_of _ _ g)

/-- An inequality between homomorphisms out of `Fr⟨G | R⟩` can be checked on generators. -/
theorem le_of_forall_of_le {h k : FrameHom (Fr R) B} (H : ∀ g, h (Fr.of R g) ≤ k (Fr.of R g))
    (x : Fr R) : h x ≤ k x := by
  obtain ⟨a, rfl⟩ := Fr.mk_surjective x
  rw [FreeFrame.eq_iSup a]
  simp only [map_iSup, map_finset_inf]
  exact iSup_mono fun s => Finset.inf_mono_fun fun g _ => H g

end Fr

/-- An order isomorphism of frames, as a frame homomorphism. -/
def frameHomOfOrderIso {A : Type v} {B : Type w} [Frame A] [Frame B] (e : A ≃o B) :
    FrameHom A B where
  toFun := e
  map_inf' := e.map_inf
  map_top' := e.map_top
  map_sSup' S := by rw [e.map_sSup, sSup_image]

/-- Two frame homomorphisms inverse to each other give an order isomorphism. -/
def orderIsoOfInverse {A : Type v} {B : Type w} [Frame A] [Frame B] (f : FrameHom A B)
    (g : FrameHom B A) (h1 : g.comp f = .id A) (h2 : f.comp g = .id B) : A ≃o B where
  toFun := f
  invFun := g
  left_inv := DFunLike.congr_fun h1
  right_inv := DFunLike.congr_fun h2
  map_rel_iff' {a b} := ⟨fun h => by
    have := OrderHomClass.mono g h
    exact (DFunLike.congr_fun h1 a).symm.trans_le (this.trans_eq (DFunLike.congr_fun h1 b)),
    fun h => OrderHomClass.mono f h⟩

/-- Definition 4.3.4, for frames. `A` is presented by `⟨G | R⟩` via `γ` if `γ` validates the
relations and the induced map from `Fr R` is bijective. The book uses the universal property
instead; `isPresentedBy_iff_existsUnique` shows that this is equivalent. -/
def IsPresentedBy {A : Type w} [Frame A] (R : FreeFrame G → FreeFrame G → Prop) (γ : G → A) :
    Prop :=
  ∃ h : Validates R γ, Function.Bijective (Fr.lift γ h)

section Universal

variable {A : Type w} [Frame A] {γ : G → A}

/-- `IsPresentedBy` implies the universal property of Definition 4.3.4. -/
theorem IsPresentedBy.existsUnique_lift (hγ : IsPresentedBy R γ) (φ : G → B)
    (h : Validates R φ) : ∃! f : FrameHom A B, ∀ g, f (γ g) = φ g := by
  obtain ⟨hv, hb⟩ := hγ
  let e : Fr R ≃ A := Equiv.ofBijective _ hb
  have he : ∀ a, Fr.lift γ hv (e.symm a) = a := e.apply_symm_apply
  let k : FrameHom A (Fr R) :=
    { toFun := e.symm
      map_top' := hb.1 (by rw [he, map_top])
      map_inf' := fun a b => hb.1 (by rw [he, map_inf (Fr.lift γ hv), he, he])
      map_sSup' := fun T => hb.1 (by
        rw [he, map_sSup (Fr.lift γ hv), Set.image_image]; simp only [he, Set.image_id']) }
  have hk : ∀ g, k (γ g) = Fr.of R g := fun g => hb.1 ((he _).trans (Fr.lift_of γ hv g).symm)
  refine ⟨(Fr.lift φ h).comp k, fun g => ?_, fun f hf => ?_⟩
  · rw [FrameHom.comp_apply, hk, Fr.lift_of]
  · have : f.comp (Fr.lift γ hv) = Fr.lift φ h := Fr.hom_ext fun g => by
      rw [FrameHom.comp_apply, Fr.lift_of, Fr.lift_of, hf]
    refine FrameHom.ext fun a => ?_
    rw [FrameHom.comp_apply, ← this, FrameHom.comp_apply]
    exact congrArg f (he a).symm

theorem IsPresentedBy.exists_lift_eq (hγ : IsPresentedBy R γ) (a : A) :
    ∃ x, FreeFrame.lift γ x = a := by
  obtain ⟨hv, hb⟩ := hγ
  obtain ⟨y, rfl⟩ := hb.2 a
  obtain ⟨x, rfl⟩ := Fr.mk_surjective y
  exact ⟨x, (Fr.lift_mk γ hv x).symm⟩

theorem isPresentedBy_of (R : FreeFrame G → FreeFrame G → Prop) : IsPresentedBy R (Fr.of R) :=
  ⟨Fr.validates_of, by
    have : Fr.lift (Fr.of R) Fr.validates_of = FrameHom.id _ := Fr.hom_ext fun g => Fr.lift_of _ _ g
    rw [this]
    exact Function.bijective_id⟩

/-- To show that `A` is presented by `⟨G | R⟩`, it is enough to give a homomorphism from `A` to
`Fr R` that is inverse to the canonical one. -/
theorem IsPresentedBy.of_inverse (h : Validates R γ) (k : FrameHom A (Fr R))
    (h1 : ∀ g, k (γ g) = Fr.of R g) (h2 : ∀ a, Fr.lift γ h (k a) = a) : IsPresentedBy R γ := by
  have h1' : k.comp (Fr.lift γ h) = .id _ :=
    Fr.hom_ext fun g => (congrArg k (Fr.lift_of γ h g)).trans (h1 g)
  exact ⟨h, Function.bijective_iff_has_inverse.2 ⟨k, DFunLike.congr_fun h1', h2⟩⟩

/-- A presentation can be transported along a bijective homomorphism. -/
theorem IsPresentedBy.comp_bijective {C : Type v} [Frame C] (hγ : IsPresentedBy R γ)
    (f : FrameHom A C) (hf : Function.Bijective f) : IsPresentedBy R (f ∘ γ) := by
  obtain ⟨h, hb⟩ := hγ
  have h' : Validates R (f ∘ γ) := fun a b hab => by
    rw [FreeFrame.lift_comp, FreeFrame.lift_comp]
    exact OrderHomClass.mono f (h a b hab)
  have e : Fr.lift (f ∘ γ) h' = f.comp (Fr.lift γ h) := Fr.hom_ext fun g =>
    (Fr.lift_of _ h' g).trans (congrArg f (Fr.lift_of γ h g)).symm
  exact ⟨h', e ▸ hf.comp hb⟩

/-- Definition 4.3.4 in the form of the book, for frames: `A` is presented by `⟨G | R⟩` iff it is a
model of the presentation, and has a unique homomorphism to every other model that respects the
generators. The models range over the universe of `A` and `G`;
`IsPresentedBy.existsUnique_lift` gives the property for models in any universe. -/
theorem isPresentedBy_iff_existsUnique {A : Type u} [Frame A] {γ : G → A} :
    IsPresentedBy R γ ↔ Validates R γ ∧ ∀ (B : Type u) [Frame B] (φ : G → B), Validates R φ →
      ∃! f : FrameHom A B, ∀ g, f (γ g) = φ g := by
  refine ⟨fun h => ⟨h.1, fun B _ φ hφ => h.existsUnique_lift φ hφ⟩, fun ⟨h, H⟩ => ?_⟩
  obtain ⟨k, hk, -⟩ := H (Fr R) (Fr.of R) Fr.validates_of
  have e : (Fr.lift γ h).comp k = .id A := (H A γ h).unique
    (fun g => (congrArg (Fr.lift γ h) (hk g)).trans (Fr.lift_of γ h g)) fun _ => rfl
  exact .of_inverse h k hk (DFunLike.congr_fun e)

/-- Proposition 4.3.5, for frames. The frame presented by generators and relations is unique up to
isomorphism, and there is only one isomorphism that respects the generators. -/
theorem IsPresentedBy.existsUnique_orderIso {A' : Type v} [Frame A'] {γ' : G → A'}
    (hγ : IsPresentedBy R γ) (hγ' : IsPresentedBy R γ') : ∃! e : A ≃o A', ∀ g, e (γ g) = γ' g := by
  obtain ⟨f, hf, hf'⟩ := hγ.existsUnique_lift γ' hγ'.1
  obtain ⟨k, hk, -⟩ := hγ'.existsUnique_lift γ hγ.1
  have h1 : k.comp f = .id A := (hγ.existsUnique_lift γ hγ.1).unique
    (fun g => (congrArg k (hf g)).trans (hk g)) fun _ => rfl
  have h2 : f.comp k = .id A' := (hγ'.existsUnique_lift γ' hγ'.1).unique
    (fun g => (congrArg f (hk g)).trans (hf g)) fun _ => rfl
  refine ⟨orderIsoOfInverse f k h1 h2, hf, fun e he => OrderIso.ext (funext fun a => ?_)⟩
  exact DFunLike.congr_fun (hf' (frameHomOfOrderIso e) he) a

end Universal

section Canonical

variable (A : Type u) [Frame A]

/-- The equations in the proof of Proposition 4.4.4. -/
inductive CanonicalRel : FreeFrame A → FreeFrame A → Prop
  | top : CanonicalRel ⊤ (.of ⊤)
  | inf (a b : A) : CanonicalRel (.of a ⊓ .of b) (.of (a ⊓ b))
  | sSup (T : Set A) : CanonicalRel (⨆ a ∈ T, .of a) (.of (sSup T))

theorem validates_canonicalRel_iff {A : Type u} [Frame A] {φ : A → B} :
    Validates (SymmRel (CanonicalRel A)) φ ↔
      φ ⊤ = ⊤ ∧ (∀ a b, φ (a ⊓ b) = φ a ⊓ φ b) ∧ ∀ T, φ (sSup T) = ⨆ a ∈ T, φ a := by
  rw [validates_symmRel_iff]
  constructor
  · intro h
    refine ⟨?_, fun a b => ?_, fun T => ?_⟩
    · simpa using (h _ _ .top).symm
    · simpa using (h _ _ (.inf a b)).symm
    · simpa [map_iSup] using (h _ _ (.sSup T)).symm
  · rintro ⟨h1, h2, h3⟩ _ _ (_ | ⟨a, b⟩ | T)
    · simp [h1]
    · simp [h2]
    · simp [map_iSup, h3]

/-- Proposition 4.4.4. Every frame has a presentation, with its own elements as generators. -/
theorem isPresentedBy_canonicalRel :
    IsPresentedBy (SymmRel (CanonicalRel A)) (id : A → A) := by
  have hid : Validates (SymmRel (CanonicalRel A)) (id : A → A) :=
    validates_canonicalRel_iff.2 ⟨rfl, fun _ _ => rfl, fun T => sSup_eq_iSup⟩
  obtain ⟨h1, h2, h3⟩ := validates_canonicalRel_iff.1
    (Fr.validates_of (R := SymmRel (CanonicalRel A)))
  let k : FrameHom A (Fr (SymmRel (CanonicalRel A))) :=
    { toFun := Fr.of _
      map_top' := h1
      map_inf' := h2
      map_sSup' := fun T => (h3 T).trans sSup_image.symm }
  have hk : k.comp (Fr.lift id hid) = FrameHom.id _ := Fr.hom_ext fun a => by
    rw [FrameHom.comp_apply, Fr.lift_of]; rfl
  exact ⟨hid, Function.LeftInverse.injective (g := k) fun x => DFunLike.congr_fun hk x,
    fun a => ⟨Fr.of _ a, Fr.lift_of _ hid a⟩⟩

end Canonical

section CIdeal

variable {S : Type u} [SemilatticeInf S] [OrderTop S]

/-- The equations expressing that a function on `S` preserves finite meets and transforms the
covers in `C` to joins. -/
inductive SiteRel (C : Set S → S → Prop) : FreeFrame S → FreeFrame S → Prop
  | top : SiteRel C ⊤ (.of ⊤)
  | inf (a b : S) : SiteRel C (.of a ⊓ .of b) (.of (a ⊓ b))
  | cover (U : Set S) (a : S) (h : C U a) : SiteRel C (⨆ x ∈ U, .of x) (.of a)

theorem validates_siteRel_iff {C : Set S → S → Prop} {φ : S → B} :
    Validates (SymmRel (SiteRel C)) φ ↔
      φ ⊤ = ⊤ ∧ (∀ a b, φ (a ⊓ b) = φ a ⊓ φ b) ∧ TransformsCovers C φ := by
  rw [validates_symmRel_iff]
  constructor
  · intro h
    refine ⟨?_, fun a b => ?_, fun U a hU => ?_⟩
    · simpa using (h _ _ .top).symm
    · simpa using (h _ _ (.inf a b)).symm
    · simpa [map_iSup, sSup_image] using h _ _ (.cover U a hU)
  · rintro ⟨h1, h2, h3⟩ _ _ (_ | ⟨a, b⟩ | ⟨U, a, hU⟩)
    · simp [h1]
    · simp [h2]
    · simpa [map_iSup, sSup_image] using h3 U a hU

/-- Theorem 4.4.2 restated: the frame of `C`-ideals is presented by the site. -/
theorem isPresentedBy_cIdeal {C : Set S → S → Prop} (hC : IsCoverRel C) :
    IsPresentedBy (SymmRel (SiteRel C)) (CIdeal.principal (Coverage.generate C)) := by
  have hp : Validates (SymmRel (SiteRel C)) (CIdeal.principal (Coverage.generate C)) :=
    validates_siteRel_iff.2 ⟨CIdeal.principal_top, CIdeal.principal_inf, fun U a hU =>
      CIdeal.transformsCovers_principal U a (Coverage.generate_covers hC hU)⟩
  obtain ⟨h1, h2, h3⟩ := validates_siteRel_iff.1 (Fr.validates_of (R := SymmRel (SiteRel C)))
  let k := CIdeal.lift (Fr.of _) h1 h2 (h3.generate h2)
  have hk : k.comp (Fr.lift _ hp) = FrameHom.id _ := Fr.hom_ext fun a => by
    rw [FrameHom.comp_apply, Fr.lift_of, CIdeal.lift_principal]; rfl
  have hk' : (Fr.lift _ hp).comp k = FrameHom.id _ := CIdeal.hom_ext fun a => by
    rw [FrameHom.comp_apply, CIdeal.lift_principal, Fr.lift_of]; rfl
  exact ⟨hp, Function.LeftInverse.injective (g := k) fun x => DFunLike.congr_fun hk x,
    Function.RightInverse.surjective (g := k) fun x => DFunLike.congr_fun hk' x⟩

end CIdeal

end TopologyViaLogic
