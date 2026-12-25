module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.Category.BddDistLat
public import Mathlib.Order.Category.BoolAlg
public import Mathlib.Order.Category.FinPartOrd
public import Mathlib.Topology.Category.Locale
public import Mathlib.Topology.Category.Profinite.Basic
public import TopologyViaLogic.Chapter9.StoneSpace

/-!
# Chapter 9: Stone dualities as equivalences of categories

The book states its Stone dualities as correspondences of objects and of maps. Here they are
equivalences between categories, using the category theory of Mathlib.

* `localeEquivalence`: localic systems and the category `Locale` of Mathlib, the opposite of the
  category of frames (Section 5.4).
* `spectralEquivalence`: spectral locales, with the maps that preserve compact opens, and the
  opposite of the category of bounded distributive lattices (Section 9.2).
* `spectralAlgebraicEquivalence`: Theorem 9.3.8.
* `finiteLocaleEquivalence`: Theorem 9.4.2.
* `stoneEquivalence`: Theorem 9.5.4, and `profiniteEquivalence`, `profiniteEquivBoolAlgOp` for
  Mathlib's category of profinite spaces.
-/

@[expose] public section

open CategoryTheory Opposite Order Order.Ideal TopologicalSpace

universe u v

namespace TopologyViaLogic

namespace TopSystem

/-- Topological systems and continuous maps form a category (Section 5.2). -/
instance : Category TopSystem.{u, v} where
  Hom D E := Hom D E
  id D := Hom.id D
  comp f g := f ⨾ g

/-- A homeomorphism is an isomorphism in the category of topological systems. -/
def Homeo.toIso {D E : TopSystem.{u, v}} (h : Homeo D E) : D ≅ E :=
  ⟨h.hom, h.inv, h.hom_inv, h.inv_hom⟩

section Localic

/-- The category of localic systems. -/
abbrev LocalicSystem := ObjectProperty.FullSubcategory (IsLocalic : TopSystem.{u, u} → Prop)

/-- The functor that takes a localic system to its frame of opens. -/
def localicToLocale : LocalicSystem.{u} ⥤ Locale.{u} where
  obj D := op (Frm.of D.obj.Ω)
  map f := (Frm.ofHom f.hom.Ω).op

instance : localicToLocale.{u}.Faithful where
  map_injective {_ E} f g h := by
    have hΩ : f.hom.Ω = g.hom.Ω := congrArg (fun k => Frm.Hom.hom (Quiver.Hom.unop k)) h
    refine ObjectProperty.hom_ext _ (Hom.ext (funext fun x => ?_) hΩ)
    refine (isLocalic_iff_bijective.1 E.property).1 (DFunLike.ext _ _ fun b => propext ?_)
    rw [← f.hom.sat_iff, ← g.hom.sat_iff, hΩ]

instance : localicToLocale.{u}.Full where
  map_surjective {_ E} φ :=
    ⟨ObjectProperty.homMk (E.property.homOfFrameHom φ.unop.hom), Quiver.Hom.unop_inj <|
      Frm.hom_ext <| DFunLike.ext _ _ fun a => E.property.homOfFrameHom_Ω φ.unop.hom a⟩

instance : localicToLocale.{u}.EssSurj where
  mem_essImage A := ⟨⟨ofFrame A.unop, isLocalic_ofFrame _⟩, ⟨Iso.refl _⟩⟩

instance : localicToLocale.{u}.IsEquivalence where

/-- Section 5.4: localic systems are equivalent to the opposite of the category of frames. -/
noncomputable def localeEquivalence : LocalicSystem.{u} ≌ Locale.{u} :=
  localicToLocale.asEquivalence

end Localic

section Spectral

/-- The category of spectral locales, whose morphisms are the continuous maps `f` for which `Ωf`
maps compact opens to compact opens. -/
structure SpectralLocale where
  /-- The underlying system. -/
  toSystem : TopSystem.{u, u}
  isSpectral : toSystem.IsSpectral

namespace SpectralLocale

/-- A continuous map under which the inverse images of compact opens are compact. -/
@[ext] structure Hom (D E : SpectralLocale.{u}) where
  /-- The underlying continuous map. -/
  hom : TopSystem.Hom D.toSystem E.toSystem
  isCompactElement_map : ∀ b, IsCompactElement b → IsCompactElement (hom.Ω b)

instance : Category SpectralLocale.{u} where
  Hom D E := Hom D E
  id D := ⟨.id D.toSystem, fun _ h => h⟩
  comp f g := ⟨f.hom ⨾ g.hom, fun _ h => f.2 _ (g.2 _ h)⟩

/-- A homeomorphism preserves compact opens in both directions. -/
def isoOfHomeo {D E : SpectralLocale.{u}} (h : Homeo D.toSystem E.toSystem) : D ≅ E where
  hom := ⟨h.hom, fun _ hb => hb.orderIso h.orderIso⟩
  inv := ⟨h.inv, fun _ hb => hb.orderIso h.symm.orderIso⟩
  hom_inv_id := Hom.ext h.hom_inv
  inv_hom_id := Hom.ext h.inv_hom

instance (D : SpectralLocale.{u}) : IsCoherentFrame D.toSystem.Ω := D.isSpectral.coherent

/-- The lattice homomorphism between compact opens given by a morphism. -/
def Hom.compactsMap {D E : SpectralLocale.{u}} (f : Hom D E) :
    BoundedLatticeHom (Compacts E.toSystem.Ω) (Compacts D.toSystem.Ω) where
  toFun k := ⟨f.hom.Ω k.1, f.isCompactElement_map _ k.2⟩
  map_sup' k l := Subtype.ext (map_sup f.hom.Ω k.1 l.1)
  map_inf' k l := Subtype.ext (map_inf f.hom.Ω k.1 l.1)
  map_top' := Subtype.ext (map_top f.hom.Ω)
  map_bot' := Subtype.ext (map_bot f.hom.Ω)

end SpectralLocale

/-- `Spec`, as a functor on the opposite of the category of distributive lattices. -/
def specFunctor : BddDistLat.{u}ᵒᵖ ⥤ SpectralLocale.{u} where
  obj K := ⟨spectrum K.unop, isSpectral_spectrum _⟩
  map f := ⟨spectrumMap f.unop.hom, exists_spectrumMap_eq_iff.1 ⟨_, rfl⟩⟩
  map_id _ := SpectralLocale.Hom.ext <| spectrumMap_id
  map_comp f g := SpectralLocale.Hom.ext <| spectrumMap_comp f.unop.hom g.unop.hom

/-- `KΩ`, as a functor to the opposite of the category of distributive lattices. -/
def compactOpensFunctor : SpectralLocale.{u} ⥤ BddDistLat.{u}ᵒᵖ where
  obj D := op (BddDistLat.of (Compacts D.toSystem.Ω))
  map f := (BddDistLat.ofHom f.compactsMap).op

instance : specFunctor.{u}.Faithful where
  map_injective h := Quiver.Hom.unop_inj <| BddDistLat.hom_ext <|
    spectrumMap_injective (congrArg SpectralLocale.Hom.hom h)

instance : specFunctor.{u}.Full where
  map_surjective φ :=
    let ⟨f, hf⟩ := exists_spectrumMap_eq_iff.2 φ.isCompactElement_map
    ⟨(BddDistLat.ofHom f).op, SpectralLocale.Hom.ext hf⟩

instance : specFunctor.{u}.EssSurj where
  mem_essImage D := ⟨op (BddDistLat.of (Compacts D.toSystem.Ω)),
    ⟨SpectralLocale.isoOfHomeo D.isSpectral.homeoSpectrum.symm⟩⟩

instance : specFunctor.{u}.IsEquivalence where

/-- Section 9.2: spectral locales, with the maps that preserve compact opens, are dual to
distributive lattices. -/
noncomputable def spectralEquivalence : BddDistLat.{u}ᵒᵖ ≌ SpectralLocale.{u} :=
  specFunctor.asEquivalence

/-- Naturality of the isomorphism between `K` and the compact opens of `Spec K`. -/
theorem compactsMap_compactsIdealIso {K L : BddDistLat.{u}ᵒᵖ} (f : K ⟶ L) (x : L.unop) :
    (specFunctor.map f).compactsMap (compactsIdealIso L.unop x) =
      compactsIdealIso K.unop (f.unop.hom x) :=
  Subtype.ext (spectrumMap_Ω_principal f.unop.hom x)

/-- `K` is naturally isomorphic to the lattice of compact opens of `Spec K`. -/
noncomputable def specCompIso : specFunctor.{u} ⋙ compactOpensFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K => (BddDistLat.Iso.mk (β := .of (Compacts (Ideal K.unop)))
    (compactsIdealIso K.unop)).op)
    fun f => Quiver.Hom.unop_inj <| BddDistLat.ext (compactsMap_compactsIdealIso f)

/-- The inverse of `Spec` in the duality is `KΩ`. -/
noncomputable def spectralEquivalenceInverseIso :
    spectralEquivalence.{u}.inverse ≅ compactOpensFunctor :=
  (Functor.rightUnitor _).symm ≪≫ Iso.inverseCompIso (G := spectralEquivalence) specCompIso.symm

end Spectral

section Scott

/-- The category of algebraic dcpos with the 2/3 SFP property, whose morphisms are the functions
that preserve directed joins. -/
structure TwoThirdsSFPDcpo where
  /-- The underlying type. -/
  carrier : Type u
  [str : PartialOrder carrier]
  isAlgebraicDcpo : IsAlgebraicDcpo carrier
  twoThirdsSFP : TwoThirdsSFP (Compacts carrier)

namespace TwoThirdsSFPDcpo

attribute [instance] str

instance : CoeSort TwoThirdsSFPDcpo.{u} (Type u) := ⟨carrier⟩

/-- A function that preserves directed joins. -/
@[ext] structure Hom (X Y : TwoThirdsSFPDcpo.{u}) where
  /-- The underlying function. -/
  toFun : X → Y
  scottContinuous : UpperScottContinuous toFun

instance : Category TwoThirdsSFPDcpo.{u} where
  Hom X Y := Hom X Y
  id X := ⟨_root_.id, .id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, f.2.comp g.2⟩

/-- Isomorphic posets are isomorphic objects. -/
def isoOfOrderIso {X Y : TwoThirdsSFPDcpo.{u}} (e : X ≃o Y) : X ≅ Y where
  hom := ⟨e, fun _ _ _ _ h => e.isLUB_image'.2 h⟩
  inv := ⟨e.symm, fun _ _ _ _ h => e.symm.isLUB_image'.2 h⟩
  hom_inv_id := Hom.ext (funext e.symm_apply_apply)
  inv_hom_id := Hom.ext (funext e.apply_symm_apply)

end TwoThirdsSFPDcpo

/-- The category of spectral algebraic locales. -/
abbrev SpectralAlgebraicLocale :=
  ObjectProperty.FullSubcategory (IsSpectralAlgebraic : TopSystem.{u, u} → Prop)

/-- The functor that gives a dcpo its Scott topology. -/
def scottFunctor : TwoThirdsSFPDcpo.{u} ⥤ SpectralAlgebraicLocale.{u} where
  obj X := ⟨scottSystem X, X.isAlgebraicDcpo.isSpectralAlgebraic X.twoThirdsSFP⟩
  map {X Y} f := ObjectProperty.homMk ((scottHomEquiv X Y).symm ⟨f.toFun, f.scottContinuous⟩)

/-- The functor that takes the points, with the specialization order. -/
def pointsFunctor : SpectralAlgebraicLocale.{u} ⥤ TwoThirdsSFPDcpo.{u} where
  obj D :=
    { carrier := D.obj.pt
      str := D.property.localic.specPartialOrder
      isAlgebraicDcpo := D.property.isAlgebraicDcpo_pt
      twoThirdsSFP := D.property.twoThirdsSFP }
  map {D E} f := ⟨f.hom.pt, (D.property.homEquiv E.property f.hom).2⟩

instance : scottFunctor.{u}.Faithful where
  map_injective {X Y} f g h := by
    have := (scottHomEquiv X Y).symm.injective (congrArg InducedCategory.Hom.hom h)
    exact TwoThirdsSFPDcpo.Hom.ext (congrArg Subtype.val this)

instance : scottFunctor.{u}.Full where
  map_surjective {X Y} φ :=
    let f := scottHomEquiv X Y φ.hom
    ⟨⟨f.1, f.2⟩, ObjectProperty.hom_ext _ ((scottHomEquiv X Y).symm_apply_apply φ.hom)⟩

instance : scottFunctor.{u}.EssSurj where
  mem_essImage D := ⟨pointsFunctor.obj D,
    ⟨ObjectProperty.isoMk _ D.property.homeoScott.symm.toIso⟩⟩

instance : scottFunctor.{u}.IsEquivalence where

/-- Theorem 9.3.8, Stone duality for spectral algebraic locales: they are equivalent to the
algebraic dcpos with the 2/3 SFP property, under the Scott topology. -/
noncomputable def spectralAlgebraicEquivalence :
    TwoThirdsSFPDcpo.{u} ≌ SpectralAlgebraicLocale.{u} :=
  scottFunctor.asEquivalence

/-- The specialization order of the Scott topology is the given order, naturally. -/
def scottCompIso : scottFunctor.{u} ⋙ pointsFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => TwoThirdsSFPDcpo.isoOfOrderIso
    { toEquiv := Equiv.refl X.carrier
      map_rel_iff' := spec_scottSystem_iff.symm }) fun _ => rfl

/-- The inverse of the Scott topology in the duality takes the points. -/
noncomputable def spectralAlgebraicEquivalenceInverseIso :
    spectralAlgebraicEquivalence.{u}.inverse ≅ pointsFunctor :=
  (Functor.rightUnitor _).symm ≪≫
    Iso.inverseCompIso (G := spectralAlgebraicEquivalence) scottCompIso.symm

end Scott

section Finite

/-- The category of finite locales. -/
abbrev FiniteLocale :=
  ObjectProperty.FullSubcategory fun D : TopSystem.{u, u} => D.IsLocalic ∧ Finite D.Ω

/-- The functor that gives a finite poset its Scott topology. -/
def finiteScottFunctor : FinPartOrd.{u} ⥤ FiniteLocale.{u} where
  obj X := ⟨scottSystem X, isLocalic_and_finite_iff_exists.2 ⟨X, _, inferInstance, ⟨.refl _⟩⟩⟩
  map {X Y} f := ObjectProperty.homMk ((scottHomEquiv X Y).symm
    ⟨f.hom.hom, upperScottContinuous_iff_monotone.2 f.hom.hom.monotone⟩)

instance : finiteScottFunctor.{u}.Faithful where
  map_injective {X Y} f g h := by
    have := (scottHomEquiv X Y).symm.injective (congrArg InducedCategory.Hom.hom h)
    exact ConcreteCategory.hom_ext _ _ (congrFun (congrArg Subtype.val this))

instance : finiteScottFunctor.{u}.Full where
  map_surjective {X Y} φ :=
    let f := scottHomEquiv X Y φ.hom
    ⟨FinPartOrd.ofHom ⟨f.1, upperScottContinuous_iff_monotone.1 f.2⟩,
      ObjectProperty.hom_ext _ ((scottHomEquiv X Y).symm_apply_apply φ.hom)⟩

instance : finiteScottFunctor.{u}.EssSurj where
  mem_essImage D := by
    obtain ⟨X, _, _, ⟨h⟩⟩ := isLocalic_and_finite_iff_exists.1 D.property
    have := Fintype.ofFinite X
    exact ⟨FinPartOrd.of X, ⟨ObjectProperty.isoMk _ h.symm.toIso⟩⟩

instance : finiteScottFunctor.{u}.IsEquivalence where

/-- Theorem 9.4.2, Stone duality for finite locales: they are equivalent to finite posets and
monotone functions. -/
noncomputable def finiteLocaleEquivalence : FinPartOrd.{u} ≌ FiniteLocale.{u} :=
  finiteScottFunctor.asEquivalence

end Finite

section Stone

/-- The category of Stone spaces, with all continuous maps. -/
abbrev StoneLocale := ObjectProperty.FullSubcategory (IsStone : TopSystem.{u, u} → Prop)

/-- `Spec`, as a functor on the opposite of the category of Boolean algebras. -/
def stoneFunctor : BoolAlg.{u}ᵒᵖ ⥤ StoneLocale.{u} where
  obj B := ⟨spectrum B.unop, isStone_spectrum _⟩
  map f := ObjectProperty.homMk (spectrumMap f.unop.hom)
  map_id _ := ObjectProperty.hom_ext _ <| spectrumMap_id
  map_comp f g := ObjectProperty.hom_ext _ <| spectrumMap_comp f.unop.hom g.unop.hom

instance : stoneFunctor.{u}.Faithful where
  map_injective h := Quiver.Hom.unop_inj <| BoolAlg.hom_ext <|
    spectrumMap_injective (congrArg InducedCategory.Hom.hom h)

instance : stoneFunctor.{u}.Full where
  map_surjective φ :=
    let ⟨f, hf⟩ := spectrumHomEquiv.surjective φ.hom
    ⟨(BoolAlg.ofHom f).op, ObjectProperty.hom_ext _ hf⟩

/-- A Stone space is the spectrum of a Boolean algebra, that of its compact opens. -/
theorem IsStone.exists_homeo_spectrum {D : TopSystem.{u, u}} (hD : D.IsStone) :
    ∃ (B : Type u) (_ : BooleanAlgebra B), Nonempty (Homeo D (spectrum B)) := by
  have := hD.coherent
  have : ComplementedLattice (Compacts D.Ω) := ⟨fun k => by
    obtain ⟨c, hc, h⟩ := hD.exists_isCompl k.1 k.2
    exact ⟨⟨c, hc⟩, isCompl_iff.2 ⟨disjoint_iff.2 (Subtype.ext h.inf_eq_bot),
      codisjoint_iff.2 (Subtype.ext h.sup_eq_top)⟩⟩⟩
  exact ⟨Compacts D.Ω, DistribLattice.booleanAlgebraOfComplemented _,
    ⟨hD.toIsSpectral.homeoSpectrum⟩⟩

instance : stoneFunctor.{u}.EssSurj where
  mem_essImage D := by
    obtain ⟨B, _, ⟨h⟩⟩ := D.property.exists_homeo_spectrum
    exact ⟨op (BoolAlg.of B), ⟨ObjectProperty.isoMk _ h.symm.toIso⟩⟩

instance : stoneFunctor.{u}.IsEquivalence where

/-- Theorem 9.5.4, Stone duality for Stone spaces: they are dual to Boolean algebras. -/
noncomputable def stoneEquivalence : BoolAlg.{u}ᵒᵖ ≌ StoneLocale.{u} :=
  stoneFunctor.asEquivalence

/-- A profinite space, as a topological system. -/
def profiniteFunctor : Profinite.{u} ⥤ StoneLocale.{u} where
  obj X := ⟨ofSpace X, isStone_ofSpace_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩⟩
  map {X Y} f := ObjectProperty.homMk ((homSpaceEquiv X Y).symm f.hom.hom)

instance : profiniteFunctor.{u}.Faithful where
  map_injective {X Y} f g h := by
    have := (homSpaceEquiv X Y).symm.injective (congrArg InducedCategory.Hom.hom h)
    exact ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun this)

instance : profiniteFunctor.{u}.Full where
  map_surjective {X Y} φ :=
    let f : C(X, Y) := homSpaceEquiv X Y φ.hom
    ⟨ConcreteCategory.ofHom (C := Profinite) f,
      ObjectProperty.hom_ext _ ((homSpaceEquiv X Y).symm_apply_apply φ.hom)⟩

instance : profiniteFunctor.{u}.EssSurj where
  mem_essImage D := by
    have h : Homeo D.obj (ofSpace D.obj.pt) := D.property.toIsSpectral.isSpatial.homeoSpat
    obtain ⟨_, _, _⟩ := isStone_ofSpace_iff.1 (D.property.of_homeo h.symm)
    exact ⟨Profinite.of D.obj.pt, ⟨ObjectProperty.isoMk _ h.symm.toIso⟩⟩

instance : profiniteFunctor.{u}.IsEquivalence where

/-- The Stone spaces of the book are Mathlib's profinite spaces. -/
noncomputable def profiniteEquivalence : Profinite.{u} ≌ StoneLocale.{u} :=
  profiniteFunctor.asEquivalence

/-- Theorem 9.5.4 in terms of topological spaces: profinite spaces are dual to Boolean algebras. -/
noncomputable def profiniteEquivBoolAlgOp : Profinite.{u} ≌ BoolAlg.{u}ᵒᵖ :=
  profiniteEquivalence.trans stoneEquivalence.symm

end Stone

end TopSystem

end TopologyViaLogic
