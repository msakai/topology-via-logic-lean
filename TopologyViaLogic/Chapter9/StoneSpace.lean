module

public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.LawsonTopology
public import Mathlib.Topology.Sets.Closeds
public import TopologyViaLogic.Chapter8.Reals
public import TopologyViaLogic.Chapter9.Countability

/-!
# Section 9.5: Stone spaces

Stone spaces, Stone's representation theorem for Boolean algebras, Booleanization and the patch
topology, the Lawson topology, and ultrametrics.
-/

@[expose] public section

open Order Order.Ideal TopologicalSpace Topology

universe u v w u₁ v₁

namespace TopologyViaLogic

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u, v}}

section Stone

/-- Definition 9.5.1: a spectral system is a Stone space if `KΩD` is a Boolean algebra. -/
structure IsStone (D : TopSystem.{u, v}) : Prop extends D.IsSpectral where
  exists_isCompl : ∀ a : D.Ω, IsCompactElement a → ∃ b, IsCompactElement b ∧ IsCompl a b

/-- When the top is compact, so is every complemented element. -/
theorem isCompactElement_of_isCompl {A : Type v} [Frame A] (htop : IsCompactElement (⊤ : A))
    {a b : A} (h : IsCompl a b) : IsCompactElement a := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at htop ⊢
  intro S hne hd hS
  obtain ⟨_, ⟨s, hs, rfl⟩, h'⟩ := htop ((b ⊔ ·) '' S) (hne.image _)
    (hd.image_of_monotone fun _ _ h => sup_le_sup_left h b) (by
      rw [← h.symm.sup_eq_top]
      obtain ⟨s, hs⟩ := hne
      refine sup_le ?_ (hS.trans (sSup_le fun t ht => ?_))
      · exact le_sup_left.trans (le_sSup ⟨s, hs, rfl⟩)
      · exact le_sup_right.trans (le_sSup ⟨t, ht, rfl⟩))
  exact ⟨s, hs, h.disjoint.left_le_of_le_sup_left (le_top.trans h')⟩

theorem IsStone.isCompactElement_iff (hD : D.IsStone) {a : D.Ω} :
    IsCompactElement a ↔ ∃ b, IsCompl a b :=
  ⟨fun h => (hD.exists_isCompl a h).imp fun _ h => h.2,
    fun ⟨_, h⟩ => isCompactElement_of_isCompl hD.coherent.top_compact h⟩

theorem isStone_iff [IsCoherentFrame D.Ω] :
    D.IsStone ↔ D.IsLocalic ∧ ComplementedLattice (Compacts D.Ω) := by
  constructor
  · refine fun h => ⟨h.localic, ⟨fun a => ?_⟩⟩
    obtain ⟨b, hb, hab⟩ := h.exists_isCompl a.1 a.2
    exact ⟨⟨b, hb⟩, .of_eq (Subtype.ext hab.inf_eq_bot) (Subtype.ext hab.sup_eq_top)⟩
  · rintro ⟨hL, _⟩
    refine ⟨⟨hL, inferInstance⟩, fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := exists_isCompl (⟨a, ha⟩ : Compacts D.Ω)
    exact ⟨b.1, b.2, .of_eq (congrArg Subtype.val hb.inf_eq_bot)
      (congrArg Subtype.val hb.sup_eq_top)⟩

theorem IsStone.of_homeo (hE : E.IsStone) (h : Homeo D E) : D.IsStone where
  toIsSpectral := hE.toIsSpectral.of_homeo h
  exists_isCompl a ha := by
    obtain ⟨b, hb, hab⟩ := hE.exists_isCompl _ (ha.orderIso h.orderIso.symm)
    refine ⟨h.orderIso b, hb.orderIso _, ?_⟩
    simpa using h.orderIso.isCompl hab

theorem extent_isCompl {a b : D.Ω} (h : IsCompl a b) : D.extent b = (D.extent a)ᶜ := by
  ext x
  constructor
  · intro hb ha
    have : D.sat x (a ⊓ b) := sat_inf.2 ⟨ha, hb⟩
    rw [h.inf_eq_bot] at this
    exact not_sat_bot this
  · intro ha
    have : D.sat x (a ⊔ b) := by rw [h.sup_eq_top]; exact sat_top
    rw [map_sup] at this
    exact this.resolve_left ha

theorem IsSpatial.isCompl_iff (hD : D.IsSpatial) {a b : D.Ω} :
    IsCompl a b ↔ D.extent b = (D.extent a)ᶜ := by
  refine ⟨extent_isCompl, fun h => .of_eq (hD.ext fun x => ?_) (hD.ext fun x => ?_)⟩
  · have : D.sat x b ↔ ¬ D.sat x a := Set.ext_iff.1 h x
    rw [sat_inf, this]
    exact iff_of_false (fun h => h.2 h.1) not_sat_bot
  · have : D.sat x b ↔ ¬ D.sat x a := Set.ext_iff.1 h x
    rw [map_sup]
    exact iff_of_true ((em _).imp_right this.2) sat_top

/-- Proposition 9.5.2: a spectral space is Hausdorff iff it is a Stone space. -/
theorem IsSpectral.t2Space_iff (hD : D.IsSpectral) : T2Space D.pt ↔ D.IsStone := by
  have := hD.coherent
  constructor
  · intro _
    refine ⟨hD, fun a ha => ?_⟩
    have hc := (isCompactSet_iff_isCompact.1 (hD.isSpatial.isCompactSet_extent_iff.2 ha)).isClosed
    obtain ⟨b, hb⟩ := hc.isOpen_compl
    have hab := hD.isSpatial.isCompl_iff.2 hb
    exact ⟨b, isCompactElement_of_isCompl IsCoherentFrame.top_compact hab.symm, hab⟩
  · intro h
    refine ⟨fun x y hxy => ?_⟩
    have : ∃ a, IsCompactElement a ∧ ¬ (D.sat x a ↔ D.sat y a) := by
      by_contra! hc
      refine hxy ((isLocalic_iff_bijective.1 hD.localic).1 (DFunLike.ext _ _ fun a => ?_))
      rw [eq_iff_iff, sat_iff_exists_compact, sat_iff_exists_compact]
      exact exists_congr fun k => ⟨fun h => ⟨h.1, h.2.1, (hc k h.1).1 h.2.2⟩,
        fun h => ⟨h.1, h.2.1, (hc k h.1).2 h.2.2⟩⟩
    obtain ⟨a, ha, hne⟩ := this
    obtain ⟨b, _, hab⟩ := h.exists_isCompl a ha
    have he := extent_isCompl hab
    by_cases hx : D.sat x a
    · refine ⟨_, _, isOpen_extent a, isOpen_extent b, hx, ?_, he ▸ disjoint_compl_right⟩
      rw [he]
      exact fun hy => hne (iff_of_true hx hy)
    · refine ⟨_, _, isOpen_extent b, isOpen_extent a, ?_, ?_, he ▸ disjoint_compl_left⟩
      · rw [he]
        exact hx
      · by_contra hy
        exact hne (iff_of_false hx hy)

theorem t2Space_ofSpace_iff {X : Type u} [TopologicalSpace X] :
    T2Space (ofSpace X).pt ↔ T2Space X :=
  Iff.of_eq (congrArg (fun t => @T2Space X t) instTopologicalSpacePt_ofSpace)

/-- For spaces: the Stone spaces are the totally disconnected compact Hausdorff spaces. -/
theorem isStone_ofSpace_iff {X : Type u} [TopologicalSpace X] :
    (ofSpace X).IsStone ↔ CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X := by
  constructor
  · intro h
    have h2 : T2Space X := t2Space_ofSpace_iff.1 (h.toIsSpectral.t2Space_iff.2 h)
    have := isSpectral_ofSpace_iff_spectralSpace.1 h.toIsSpectral
    exact ⟨inferInstance, h2, inferInstance⟩
  · rintro ⟨_, _, _⟩
    have : PrespectralSpace X := .of_isTopologicalBasis
      isTopologicalBasis_isClopen fun U (hU : IsClopen U) => hU.isClosed.isCompact
    have : QuasiSeparatedSpace X := ⟨fun U V _ hU _ hV => hU.inter hV⟩
    have hs : SpectralSpace X := by constructor
    have hs := isSpectral_ofSpace_iff_spectralSpace.2 hs
    exact hs.t2Space_iff.1 (t2Space_ofSpace_iff.2 inferInstance)

/-- Lemma 9.5.3: a continuous map between Stone spaces maps compact opens to compact opens. -/
theorem IsStone.isCompactElement_map {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}
    (hD : D.IsStone) (hE : E.IsStone) (f : Hom D E) {b : E.Ω} (hb : IsCompactElement b) :
    IsCompactElement (f.Ω b) := by
  obtain ⟨c, _, h⟩ := hE.exists_isCompl b hb
  exact hD.isCompactElement_iff.2 ⟨f.Ω c, h.map f.Ω⟩

end Stone

section Representation

variable (B : Type u) [BooleanAlgebra B] (C : Type v) [BooleanAlgebra C]

theorem isStone_spectrum : (spectrum B).IsStone where
  toIsSpectral := isSpectral_spectrum B
  exists_isCompl a ha := by
    obtain ⟨x, rfl⟩ := isCompactElement_ideal_iff.1 ha
    exact ⟨principal xᶜ, isCompactElement_principal _,
      (isCompl_compl (x := x)).map (principalHom B)⟩

/-- Theorem 9.5.4, first part: a Boolean algebra `B` is isomorphic to the lattice of clopens of the
Stone space `Spec B`. -/
noncomputable def clopensIso : B ≃o Clopens (spectrum B).pt :=
  have hs := (isSpectral_spectrum B).isSpatial
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x => (⟨(spectrum B).extent (principal x),
      ⟨⟨⟨_, extent_isCompl (D := spectrum B) ((isCompl_compl (x := x)).map (principalHom B))⟩⟩,
      isOpen_extent _⟩⟩ : Clopens (spectrum B).pt))
    fun x y => ⟨fun h => principal_le_principal_iff.1 (hs.le_of_forall_sat h),
      fun h _ hx => sat_mono (principal_le_principal_iff.2 h) hx⟩)
    fun U => by
      obtain ⟨a, ha⟩ := U.isClopen'.isOpen
      obtain ⟨b, hb⟩ := U.isClopen'.isClosed.isOpen_compl
      have hab : IsCompl a b := hs.isCompl_iff.2 (hb.trans (congrArg compl ha).symm)
      obtain ⟨x, rfl⟩ := isCompactElement_ideal_iff.1
        ((isStone_spectrum B).isCompactElement_iff.2 ⟨b, hab⟩)
      exact ⟨x, Clopens.ext ha⟩

section SpectrumMap

variable {K : Type u} [DistribLattice K] [BoundedOrder K]
  {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- The continuous map `Spec L → Spec K` given by a homomorphism `K → L`. -/
def spectrumMap (f : BoundedLatticeHom K L) : Hom (spectrum L) (spectrum K) :=
  (homLocaleEquiv (Ideal L) (Ideal K)).symm (idealLift ((principalHom L).comp f))

theorem spectrumMap_Ω_principal (f : BoundedLatticeHom K L) (x : K) :
    (spectrumMap f).Ω (principal x) = principal (f x) :=
  idealLift_principal ((principalHom L).comp f) x

theorem spectrumMap_id : spectrumMap (.id K) = Hom.id (spectrum K) :=
  hom_ofFrame_ext (idealHom_ext fun x => spectrumMap_Ω_principal _ x)

theorem spectrumMap_comp {M : Type w} [DistribLattice M] [BoundedOrder M]
    (g : BoundedLatticeHom L M) (f : BoundedLatticeHom K L) :
    spectrumMap (g.comp f) = spectrumMap g ⨾ spectrumMap f :=
  hom_ofFrame_ext <| idealHom_ext fun x => (spectrumMap_Ω_principal _ x).trans <| Eq.symm <|
    (congrArg (spectrumMap g).Ω (spectrumMap_Ω_principal f x)).trans (spectrumMap_Ω_principal g _)

theorem spectrumMap_injective :
    Function.Injective (spectrumMap : BoundedLatticeHom K L → Hom (spectrum L) (spectrum K)) := by
  intro f g h
  ext x
  have hx : principal (f x) = principal (g x) := by
    rw [← spectrumMap_Ω_principal f, ← spectrumMap_Ω_principal g, h]
  exact le_antisymm (principal_le_principal_iff.1 hx.le) (principal_le_principal_iff.1 hx.ge)

/-- The continuous maps `Spec L → Spec K` that come from homomorphisms `K → L` are those that map
compact opens to compact opens. -/
theorem exists_spectrumMap_eq_iff {φ : Hom (spectrum L) (spectrum K)} :
    (∃ f, spectrumMap f = φ) ↔ ∀ b, IsCompactElement b → IsCompactElement (φ.Ω b) := by
  constructor
  · rintro ⟨f, rfl⟩ b hb
    obtain ⟨x, rfl⟩ := isCompactElement_ideal_iff.1 hb
    rw [spectrumMap_Ω_principal]
    exact isCompactElement_principal _
  · intro H
    have principal_inj {x y : L} (h : principal x = principal y) : x = y :=
      le_antisymm (principal_le_principal_iff.1 h.le) (principal_le_principal_iff.1 h.ge)
    have h (x : K) : ∃ y, principal y = φ.Ω (principal x) :=
      isCompactElement_ideal_iff.1 (H _ (isCompactElement_principal x))
    choose f hf using h
    let ψ : FrameHom (Ideal K) (Ideal L) := φ.Ω
    have hf (x : K) : principal (f x) = ψ (principal x) := hf x
    let f' : BoundedLatticeHom K L :=
      { toFun := f
        map_sup' := fun x y => principal_inj <| by
          rw [hf, principal_sup, principal_sup, map_sup, hf, hf]
        map_inf' := fun x y => principal_inj <| by
          change _ = principalHom L (f x ⊓ f y)
          rw [hf, map_inf]
          change ψ (principalHom K (x ⊓ y)) = principal (f x) ⊓ principal (f y)
          rw [map_inf, map_inf, hf, hf]
          rfl
        map_top' := principal_inj (by rw [hf, principal_top, principal_top, map_top])
        map_bot' := principal_inj (by rw [hf, principal_bot, principal_bot, map_bot]) }
    refine ⟨f', hom_ofFrame_ext (idealHom_ext fun x => ?_)⟩
    exact (spectrumMap_Ω_principal f' x).trans (hf x)

end SpectrumMap

variable {B C} in
/-- Theorem 9.5.4, second part: homomorphisms `B → C` correspond to continuous maps
`Spec C → Spec B`. -/
noncomputable def spectrumHomEquiv : BoundedLatticeHom B C ≃ Hom (spectrum C) (spectrum B) :=
  .ofBijective spectrumMap ⟨spectrumMap_injective, fun φ => exists_spectrumMap_eq_iff.2
    fun _ hb => (isStone_spectrum C).isCompactElement_map (isStone_spectrum B) φ hb⟩

end Representation

end TopSystem

section Booleanization

open TopSystem

/-- A frame homomorphism, as a homomorphism of bounded lattices. -/
def frameHomToBounded {A : Type u} {B : Type v} [Frame A] [Frame B]
    (f : FrameHom A B) : BoundedLatticeHom A B where
  toFun := f
  map_sup' := map_sup f
  map_inf' := map_inf f
  map_top' := map_top f
  map_bot' := map_bot f

variable (K : Type u) [DistribLattice K] [BoundedOrder K]

/-- The elements of `K` as sets of points of `Spec K`. -/
def pointSet : BoundedLatticeHom K (Set (FrameHom (Ideal K) Prop)) where
  toFun x := {φ | φ (principal x)}
  map_sup' x y := Set.ext fun φ => by
    simp only [Set.mem_ofPred_eq, principal_sup, map_sup]
    rfl
  map_inf' x y := Set.ext fun φ => by
    change φ (principalHom K (x ⊓ y)) ↔ _
    rw [map_inf, map_inf]
    rfl
  map_top' := Set.ext fun φ => by
    simp only [Set.mem_ofPred_eq, principal_top, map_top]
    rfl
  map_bot' := Set.ext fun φ => by
    simp only [Set.mem_ofPred_eq, principal_bot, map_bot]
    rfl

variable {K} in
@[simp] theorem mem_pointSet {x : K} {φ : FrameHom (Ideal K) Prop} :
    φ ∈ pointSet K x ↔ φ (principal x) := Iff.rfl

theorem pointSet_injective : Function.Injective (pointSet K) := by
  have key (x y : K) (h : pointSet K x = pointSet K y) : x ≤ y :=
    principal_le_principal_iff.1 ((isSpectral_spectrum K).isSpatial.le_of_forall_sat
      fun φ hφ => (Set.ext_iff.1 h φ).1 hφ)
  exact fun x y h => (key x y h).antisymm (key y x h.symm)

/-- Definition 9.5.5. The Booleanization of `K`, constructed as the Boolean algebra of sets of
points of `Spec K` generated by the elements of `K`. -/
abbrev Booleanization : Type u := BooleanSubalgebra.closure (Set.range (pointSet K))

/-- Definition 9.5.5: the universal property that characterizes the Booleanization. -/
def IsBooleanization {K : Type u} [DistribLattice K] [BoundedOrder K] {B : Type v}
    [BooleanAlgebra B] (f : BoundedLatticeHom K B) : Prop :=
  ∀ (C : Type w) [BooleanAlgebra C] (g : BoundedLatticeHom K C),
    ∃! h : BoundedLatticeHom B C, h.comp f = g

namespace Booleanization

variable {K} {C : Type v} [BooleanAlgebra C]

/-- The homomorphism from `K` to its Booleanization. -/
def of : BoundedLatticeHom K (Booleanization K) where
  toFun x := ⟨pointSet K x, BooleanSubalgebra.subset_closure ⟨x, rfl⟩⟩
  map_sup' x y := Subtype.ext (map_sup (pointSet K) x y)
  map_inf' x y := Subtype.ext (map_inf (pointSet K) x y)
  map_top' := Subtype.ext (map_top (pointSet K))
  map_bot' := Subtype.ext (map_bot (pointSet K))

/-- An induction principle for the Booleanization. -/
theorem induction {p : Booleanization K → Prop} (hof : ∀ x, p (of x)) (hbot : p ⊥)
    (hsup : ∀ a b, p a → p b → p (a ⊔ b)) (hcompl : ∀ a, p a → p aᶜ) (a : Booleanization K) :
    p a := by
  obtain ⟨S, hS⟩ := a
  induction hS using BooleanSubalgebra.closure_bot_sup_induction with
  | mem S hS => obtain ⟨x, rfl⟩ := hS; exact hof x
  | bot => exact hbot
  | sup S hS T hT ihS ihT => exact hsup _ _ ihS ihT
  | compl S hS ih => exact hcompl _ ih

theorem hom_ext {f g : BoundedLatticeHom (Booleanization K) C} (h : ∀ x, f (of x) = g (of x)) :
    f = g := by
  refine DFunLike.ext _ _ fun a => ?_
  induction a using induction with
  | hof x => exact h x
  | hbot => rw [map_bot, map_bot]
  | hsup a b iha ihb => rw [map_sup, map_sup, iha, ihb]
  | hcompl a ih => rw [map_compl', map_compl', ih]

/-- The map of points induced by a homomorphism `K → C`. -/
def pointMap (g : BoundedLatticeHom K C) (φ : FrameHom (Ideal C) Prop) :
    FrameHom (Ideal K) Prop := φ.comp (idealLift ((principalHom C).comp g))

theorem pointMap_principal (g : BoundedLatticeHom K C) (φ : FrameHom (Ideal C) Prop) (x : K) :
    pointMap g φ (principal x) = φ (principal (g x)) :=
  congrArg φ (idealLift_principal ((principalHom C).comp g) x)

theorem exists_pointSet_eq (g : BoundedLatticeHom K C) (S : Booleanization K) :
    ∃ c, pointSet C c = pointMap g ⁻¹' S.1 := by
  induction S using induction with
  | hof x => exact ⟨g x, Set.ext fun φ => (iff_of_eq (pointMap_principal g φ x)).symm⟩
  | hbot => exact ⟨⊥, map_bot _⟩
  | hsup a b iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    exact ⟨c ⊔ d, by rw [map_sup, hc, hd]; rfl⟩
  | hcompl a ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨cᶜ, by rw [map_compl', hc]; rfl⟩

/-- The extension of a homomorphism `K → C` to the Booleanization. -/
noncomputable def lift (g : BoundedLatticeHom K C) : BoundedLatticeHom (Booleanization K) C :=
  have h (S : Booleanization K) : pointSet C (exists_pointSet_eq g S).choose =
    pointMap g ⁻¹' S.1 := (exists_pointSet_eq g S).choose_spec
  { toFun := fun S => (exists_pointSet_eq g S).choose
    map_sup' := fun S T => pointSet_injective C (by rw [map_sup, h, h, h]; rfl)
    map_inf' := fun S T => pointSet_injective C (by rw [map_inf, h, h, h]; rfl)
    map_top' := pointSet_injective C (by rw [map_top, h]; rfl)
    map_bot' := pointSet_injective C (by rw [map_bot, h]; rfl) }

@[simp] theorem lift_of (g : BoundedLatticeHom K C) (x : K) : lift g (of x) = g x :=
  pointSet_injective C ((exists_pointSet_eq g (of x)).choose_spec.trans
    (Set.ext fun φ => iff_of_eq (pointMap_principal g φ x)))

end Booleanization

/-- Definition 9.5.5: every distributive lattice has a Booleanization. -/
theorem isBooleanization_of : IsBooleanization.{u, u, w} (Booleanization.of (K := K)) :=
  fun _ _ g => ⟨Booleanization.lift g, BoundedLatticeHom.ext (Booleanization.lift_of g),
    fun _ hh => Booleanization.hom_ext fun x =>
      (DFunLike.congr_fun hh x).trans (Booleanization.lift_of g x).symm⟩

end Booleanization

namespace TopSystem

attribute [local instance] specPreorder

section Patch

/-- A frame homomorphism into the opens of `E` gives a continuous map to a localic system. -/
noncomputable def IsLocalic.homOfFrameHom {D : TopSystem.{u, v}} {E : TopSystem.{w, w}}
    (hD : D.IsLocalic) (φ : FrameHom D.Ω E.Ω) : Hom E D :=
  (homFrameEquiv E D.Ω).symm φ ⨾ hD.homeoLoc.inv

theorem IsLocalic.homOfFrameHom_Ω {D : TopSystem.{u, v}} {E : TopSystem.{w, w}}
    (hD : D.IsLocalic) (φ : FrameHom D.Ω E.Ω) (a : D.Ω) : (hD.homOfFrameHom φ).Ω a = φ a :=
  congrArg φ (hD.homeoLoc.hom_Ω_inv_Ω a)

variable (D : TopSystem.{u, v}) [IsCoherentFrame D.Ω]

/-- Definition 9.5.6: the patch topology, as a system. -/
def patch : TopSystem.{v, v} := spectrum (Booleanization (Compacts D.Ω))

theorem isStone_patch : D.patch.IsStone := isStone_spectrum _

variable {D} (hD : D.IsLocalic)

/-- Definition 9.5.6: the natural map from `patch D` to `D`. -/
noncomputable def patchMap : Hom D.patch D :=
  hD.homOfFrameHom (((idealLift ((principalHom _).comp Booleanization.of) :
    FrameHom (Ideal (Compacts D.Ω)) (Ideal (Booleanization (Compacts D.Ω))))).comp
    (frameHomOfOrderIso (IsCoherentFrame.algebraic (A := D.Ω)).idealIso))

theorem patchMap_Ω (k : Compacts D.Ω) :
    (patchMap hD).Ω k.1 = principal (Booleanization.of k) := by
  refine (hD.homOfFrameHom_Ω _ _).trans ?_
  have : (IsCoherentFrame.algebraic (A := D.Ω)).idealIso k.1 = principal k :=
    Ideal.ext (Set.ext fun l => (IsAlgebraicDcpo.mem_toIdeal IsCoherentFrame.algebraic).trans
      (mem_principal (x := l) (y := k)).symm)
  exact (congrArg _ this).trans (idealLift_principal ((principalHom _).comp Booleanization.of) k)

theorem sat_patchMap_iff (φ : D.patch.pt) (k : Compacts D.Ω) :
    D.sat ((patchMap hD).pt φ) k.1 ↔ D.patch.sat φ (principal (Booleanization.of k)) := by
  rw [← patchMap_Ω hD k]
  exact ((patchMap hD).sat_iff φ k.1).symm

include hD in
/-- Points of a coherent system are determined by the compact opens they satisfy. -/
theorem IsLocalic.pt_ext {x y : D.pt} (h : ∀ k : Compacts D.Ω, D.sat x k.1 ↔ D.sat y k.1) :
    x = y := by
  refine (isLocalic_iff_bijective.1 hD).1 (DFunLike.ext _ _ fun a => ?_)
  rw [eq_iff_iff, sat_iff_exists_compact, sat_iff_exists_compact]
  exact exists_congr fun k => ⟨fun h' => ⟨h'.1, h'.2.1, (h ⟨k, h'.1⟩).1 h'.2.2⟩,
    fun h' => ⟨h'.1, h'.2.1, (h ⟨k, h'.1⟩).2 h'.2.2⟩⟩

/-- Proposition 9.5.7 (i). -/
theorem patchMap_pt_bijective : Function.Bijective (patchMap hD).pt := by
  constructor
  · intro φ ψ h
    let φ' : FrameHom (Ideal (Booleanization (Compacts D.Ω))) Prop := φ
    let ψ' : FrameHom (Ideal (Booleanization (Compacts D.Ω))) Prop := ψ
    have key : (frameHomToBounded φ').comp (principalHom _) =
        (frameHomToBounded ψ').comp (principalHom _) :=
      Booleanization.hom_ext fun k => propext <| by
        have h1 := sat_patchMap_iff hD φ k
        have h2 := sat_patchMap_iff hD ψ k
        rw [h] at h1
        exact h1.symm.trans h2
    exact idealHom_ext (f := φ') (g := ψ') fun x => DFunLike.congr_fun key x
  · intro y
    let g : BoundedLatticeHom (Compacts D.Ω) Prop := 
      (frameHomToBounded (D.sat y)).comp (compactsHom D.Ω)
    refine ⟨idealLift (Booleanization.lift g), hD.pt_ext fun k => ?_⟩
    refine (sat_patchMap_iff hD (idealLift (Booleanization.lift g)) k).trans ?_
    change idealLift (Booleanization.lift g) (principal (Booleanization.of k)) ↔ _
    rw [idealLift_principal, Booleanization.lift_of]
    rfl

omit [IsCoherentFrame D.Ω] in
variable (D) in
/-- The patch topology as a topology on the points of `D`: a subbasis is given by the compact opens
and their complements. -/
@[instance_reducible]
def patchTopology : TopologicalSpace D.pt :=
  generateFrom {U | ∃ a, IsCompactElement a ∧ (D.extent a = U ∨ (D.extent a)ᶜ = U)}

theorem isOpen_patchTopology_extent (a : D.Ω) : IsOpen[patchTopology D] (D.extent a) := by
  have : D.extent a = ⋃ k ∈ compactsBelow a, D.extent k := by
    ext x
    rw [mem_extent, sat_iff_exists_compact]
    simp [and_assoc]
  rw [this]
  exact @isOpen_biUnion _ _ (patchTopology D) _ _ fun k hk =>
    isOpen_generateFrom_of_mem ⟨k, hk.1, .inl rfl⟩

/-- The patch topology is finer than the original one. -/
theorem patchTopology_le : patchTopology D ≤ instTopologicalSpacePt D := by
  rintro _ ⟨a, rfl⟩
  exact isOpen_patchTopology_extent a

/-- Proposition 9.5.7 (ii): under the bijection of points, the topology of `patch D` is the one
generated by the compact opens of `D` and their set-theoretic complements. -/
theorem patch_topology_eq :
    instTopologicalSpacePt D.patch = (patchTopology D).induced (patchMap hD).pt := by
  have hpre (k : Compacts D.Ω) : (patchMap hD).pt ⁻¹' D.extent k.1 =
      D.patch.extent (principal (Booleanization.of k)) := Set.ext fun φ => sat_patchMap_iff hD φ k
  have hcompl (s : Booleanization (Compacts D.Ω)) :
      D.patch.extent (principal sᶜ) = (D.patch.extent (principal s))ᶜ :=
    extent_isCompl ((isCompl_compl (x := s)).map (principalHom _))
  apply le_antisymm
  · rw [← continuous_iff_le_induced, continuous_generateFrom_iff]
    rintro _ ⟨a, ha, rfl | rfl⟩
    · exact hpre ⟨a, ha⟩ ▸ isOpen_extent _
    · rw [Set.preimage_compl, hpre ⟨a, ha⟩, ← hcompl]
      exact isOpen_extent _
  · have key (s : Booleanization (Compacts D.Ω)) :
        IsClopen[(patchTopology D).induced (patchMap hD).pt] (D.patch.extent (principal s)) := by
      let _ := (patchTopology D).induced (patchMap hD).pt
      induction s using Booleanization.induction with
      | hof k =>
        rw [← hpre k]
        exact ⟨⟨⟨_, isOpen_generateFrom_of_mem ⟨k.1, k.2, .inr rfl⟩, rfl⟩⟩,
          ⟨_, isOpen_generateFrom_of_mem ⟨k.1, k.2, .inl rfl⟩, rfl⟩⟩
      | hbot =>
        have : D.patch.extent (principal (⊥ : Booleanization (Compacts D.Ω))) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun φ hφ => ?_
          let φ' : FrameHom (Ideal (Booleanization (Compacts D.Ω))) Prop := φ
          have : φ' (principal ⊥) := hφ
          rw [principal_bot, map_bot] at this
          exact this
        rw [this]
        exact isClopen_empty
      | hsup a b iha ihb =>
        have : D.patch.extent (principal (a ⊔ b)) =
            D.patch.extent (principal a) ∪ D.patch.extent (principal b) := by
          ext φ
          let φ' : FrameHom (Ideal (Booleanization (Compacts D.Ω))) Prop := φ
          change φ' (principal (a ⊔ b)) ↔ φ' (principal a) ∨ φ' (principal b)
          rw [principal_sup, map_sup]
          rfl
        rw [this]
        exact iha.union ihb
      | hcompl a ih =>
        rw [hcompl]
        exact ih.compl
    rintro _ ⟨I, rfl⟩
    let I' : Ideal (Booleanization (Compacts D.Ω)) := I
    have : D.patch.extent I = ⋃ s ∈ (I' : Set (Booleanization (Compacts D.Ω))),
        D.patch.extent (principal s) := by
      ext φ
      let φ' : FrameHom (Ideal (Booleanization (Compacts D.Ω))) Prop := φ
      have h : φ' I' ↔ ∃ s ∈ (I' : Set (Booleanization (Compacts D.Ω))), φ' (principal s) := by
        conv_lhs => rw [ideal_eq_sSup I', map_sSup, Set.image_image, sSup_Prop_eq]
        simp only [Set.mem_image]
        exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ => ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ => ⟨_, ⟨s, hs, rfl⟩, h⟩⟩
      simp only [Set.mem_iUnion, exists_prop]
      exact h
    rw [this]
    exact @isOpen_biUnion _ _ ((patchTopology D).induced (patchMap hD).pt) _ _ fun s _ =>
      @IsClopen.isOpen _ ((patchTopology D).induced (patchMap hD).pt) _ (key s)

/-- The points of `patch D` are homeomorphic to those of `D` with the patch topology. -/
noncomputable def patchHomeomorph :
    @Homeomorph D.patch.pt D.pt _ (patchTopology D) :=
  letI := patchTopology D
  (Equiv.ofBijective _ (patchMap_pt_bijective hD)).toHomeomorphOfIsInducing
    ⟨patch_topology_eq hD⟩

include hD in
/-- The patch topology makes `pt D` a Stone space. -/
theorem isStone_patchTopology : (@ofSpace D.pt (patchTopology D)).IsStone := by
  let _ := patchTopology D
  have h : (ofSpace D.patch.pt).IsStone :=
    D.isStone_patch.of_homeo D.isStone_patch.toIsSpectral.isSpatial.homeoSpat.symm
  obtain ⟨_, _, _⟩ := isStone_ofSpace_iff.1 h
  let e := patchHomeomorph hD
  exact isStone_ofSpace_iff.2 ⟨e.compactSpace, e.t2Space, e.totallyDisconnectedSpace⟩

include hD in
/-- A spectral space is a Stone space iff its topology is the patch topology. -/
theorem isStone_iff_patchTopology_eq :
    D.IsStone ↔ patchTopology D = instTopologicalSpacePt D := by
  constructor
  · intro h
    refine le_antisymm patchTopology_le (le_generateFrom ?_)
    rintro _ ⟨a, ha, rfl | rfl⟩
    · exact isOpen_extent a
    · obtain ⟨b, _, hab⟩ := h.exists_isCompl a ha
      exact extent_isCompl hab ▸ isOpen_extent b
  · intro h
    refine ⟨⟨hD, inferInstance⟩, fun a ha => ?_⟩
    have : IsOpen[patchTopology D] (D.extent a)ᶜ := isOpen_generateFrom_of_mem ⟨a, ha, .inr rfl⟩
    rw [h] at this
    obtain ⟨b, hb⟩ := this
    have hab := (IsSpectral.isSpatial ⟨hD, inferInstance⟩).isCompl_iff.2 hb
    exact ⟨b, isCompactElement_of_isCompl IsCoherentFrame.top_compact hab.symm, hab⟩

end Patch

section Lawson

/-- Definition 9.5.8: the Lawson topology, with the Scott open sets and the complements of the sets
`↑x` as a subbasis. -/
@[instance_reducible]
def lawsonTopology (P : Type u) [Preorder P] : TopologicalSpace P :=
  generateFrom ({U | IsScottOpen U} ∪ {U | ∃ x, (Set.Ici x)ᶜ = U})

/-- This is Mathlib's Lawson topology. -/
theorem lawsonTopology_eq (P : Type u) [Preorder P] : lawsonTopology P = Topology.lawson P := by
  have : {U : Set P | IsScottOpen U} = {U | IsOpen[Topology.scott P Set.univ] U} :=
    Set.ext fun U => isOpen_scott_iff.symm
  rw [lawsonTopology, generateFrom_union, this, generateFrom_setOfPred_isOpen, inf_comm]
  rfl

variable {D : TopSystem.{u, v}}

/-- Theorem 9.5.9: on the points of a spectral algebraic locale the Lawson and patch topologies are
the same. -/
theorem IsSpectralAlgebraic.lawsonTopology_eq_patchTopology (hD : D.IsSpectralAlgebraic) :
    lawsonTopology D.pt = patchTopology D := by
  have := hD.coherent
  apply le_antisymm
  · refine le_generateFrom ?_
    rintro _ ⟨a, ha, rfl | rfl⟩
    · exact isOpen_generateFrom_of_mem (.inl (hD.localic.isScottOpen_extent a))
    · obtain ⟨T, hT, rfl⟩ := hD.exists_coprimes a ha
      have : (D.extent (T.sup id))ᶜ = ⋂ p ∈ T, (D.extent p)ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_iInter, mem_extent]
        rw [sat_finsetSup]
        simp
      rw [this]
      refine @isOpen_biInter_finset _ _ (lawsonTopology D.pt) _ _ fun p hp => ?_
      refine isOpen_generateFrom_of_mem (.inr ⟨hD.localic.coprimePoint (hT p hp), ?_⟩)
      exact congrArg compl (Set.ext fun y => hD.localic.coprimePoint_spec_iff (hT p hp))
  · refine le_generateFrom ?_
    rintro U (hU | ⟨x, rfl⟩)
    · obtain ⟨a, rfl⟩ := hD.isOpen_pt_iff.2 hU
      exact isOpen_patchTopology_extent a
    · have : (Set.Ici x)ᶜ = ⋃ p ∈ {p : D.Ω | IsCompactElement p ∧ D.sat x p}, (D.extent p)ᶜ := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
        constructor
        · intro h
          by_contra! hc
          refine h fun a ha => ?_
          obtain ⟨k, hk, hka, hxk⟩ := sat_iff_exists_compact.1 ha
          exact sat_mono hka (hc k ⟨hk, hxk⟩)
        · rintro ⟨p, ⟨_, hxp⟩, hy⟩ h
          exact hy (h p hxp)
      rw [this]
      exact @isOpen_biUnion _ _ (patchTopology D) _ _ fun p hp =>
        isOpen_generateFrom_of_mem ⟨p, hp.1, .inr rfl⟩

/-- Theorem 9.5.9: hence the Lawson topology makes `pt D` a Stone space. -/
theorem IsSpectralAlgebraic.isStone_lawsonTopology (hD : D.IsSpectralAlgebraic) :
    (@ofSpace D.pt (lawsonTopology D.pt)).IsStone := by
  have := hD.coherent
  rw [hD.lawsonTopology_eq_patchTopology]
  exact isStone_patchTopology hD.localic

end Lawson

section Ultrametric

variable {D : TopSystem.{u, v}}

/-- The construction in Theorem 9.5.10. Given an enumeration `a₀, a₁, …` of the compact opens of a
Stone space, its topology is given by an ultrametric for which the distance of distinct points `x`
and `y` is `2⁻ⁿ`, where `n` is least such that `aₙ` distinguishes `x` from `y`. -/
theorem IsStone.exists_ultrametric (hD : D.IsStone) (e : ℕ → D.Ω)
    (he : Set.range e = {a | IsCompactElement a}) :
    ∃ m : MetricSpace D.pt,
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpacePt D ∧
      @IsUltrametricDist D.pt m.toDist ∧
      ∀ x y, x ≠ y → ∃ n, m.dist x y = (1 / 2) ^ n ∧ ¬ (D.sat x (e n) ↔ D.sat y (e n)) ∧
        ∀ i < n, D.sat x (e i) ↔ D.sat y (e i) := by
  classical
  have := hD.coherent
  have hcomp (n : ℕ) : IsCompactElement (e n) := (Set.ext_iff.1 he (e n)).1 ⟨n, rfl⟩
  have hsurj (k : D.Ω) (hk : IsCompactElement k) : ∃ n, e n = k := (Set.ext_iff.1 he k).2 hk
  let f : D.pt → ∀ _ : ℕ, Bool := fun x n => decide (D.sat x (e n))
  have hf (x : D.pt) (n : ℕ) : f x n = true ↔ D.sat x (e n) := decide_eq_true_iff
  have hinj : Function.Injective f := fun x y h => hD.localic.pt_ext fun k => by
    obtain ⟨n, hn⟩ := hsurj k.1 k.2
    rw [← hn, ← hf, ← hf, h]
  let m₀ : MetricSpace (∀ _ : ℕ, Bool) := PiNat.metricSpace
  refine ⟨.induced f hinj m₀, ?_, ?_,
    fun x y hxy => ?_⟩
  rotate_left
  · exact @IsUltrametricDist.mk D.pt (MetricSpace.induced f hinj m₀).toDist
      fun x y z => PiNat.dist_triangle_nonarch (f x) (f y) (f z)
  rotate_left
  · change Pi.topologicalSpace.induced f = _
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      have : D.extent a = ⋃ k ∈ {k | IsCompactElement (e k) ∧ e k ≤ a}, D.extent (e k) := by
        ext x
        simp only [Set.mem_iUnion, exists_prop, mem_extent, Set.mem_ofPred_eq]
        rw [sat_iff_exists_compact]
        constructor
        · rintro ⟨k, hk, hka, hx⟩
          obtain ⟨n, rfl⟩ := hsurj k hk
          exact ⟨n, ⟨hk, hka⟩, hx⟩
        · exact fun ⟨n, ⟨hk, hka⟩, hx⟩ => ⟨_, hk, hka, hx⟩
      rw [this]
      refine @isOpen_biUnion _ _ (Pi.topologicalSpace.induced f) _ _ fun n _ => ?_
      refine ⟨(fun g : ∀ _ : ℕ, Bool => g n) ⁻¹' {true},
        (isOpen_discrete _).preimage (continuous_apply n), Set.ext fun x => hf x n⟩
    · rw [← continuous_iff_le_induced]
      refine continuous_pi fun n => continuous_discrete_rng.2 fun b => ?_
      obtain ⟨c, _, hc⟩ := hD.exists_isCompl _ (hcomp n)
      cases b with
      | true => exact ⟨e n, Set.ext fun x => (hf x n).symm⟩
      | false =>
        refine ⟨c, (extent_isCompl hc).trans (Set.ext fun x => ?_)⟩
        exact (not_congr (hf x n)).symm.trans (Bool.not_eq_true _).to_iff
  · refine ⟨PiNat.firstDiff (f x) (f y), PiNat.dist_eq_of_ne (hinj.ne hxy), fun h => ?_,
      fun i hi => ?_⟩
    · exact PiNat.apply_firstDiff_ne (hinj.ne hxy) (Bool.eq_iff_iff.2 (by rw [hf, hf, h]))
    · rw [← hf, ← hf, PiNat.apply_eq_of_lt_firstDiff hi]

/-- Theorem 9.5.10: a second countable spectral locale is a Stone space iff its topology is given by
an ultrametric on the points. -/
theorem IsSpectral.isStone_iff_ultrametric (hD : D.IsSpectral) (h2 : D.IsSecondCountable) :
    D.IsStone ↔ ∃ m : MetricSpace D.pt,
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpacePt D ∧
        @IsUltrametricDist D.pt m.toDist := by
  constructor
  · intro h
    have := hD.isSecondCountable_iff.1 h2
    have hc : {a : D.Ω | IsCompactElement a}.Countable := Set.countable_coe_iff.1 this
    obtain ⟨e, he⟩ := hc.exists_eq_range ⟨⊥, .bot⟩
    obtain ⟨m, hm, hu, _⟩ := h.exists_ultrametric e he.symm
    exact ⟨m, hm, hu⟩
  · rintro ⟨m, hm, _⟩
    refine hD.t2Space_iff.1 ?_
    rw [← hm]
    infer_instance

end Ultrametric

end TopSystem

end TopologyViaLogic
