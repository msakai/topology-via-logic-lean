module

public import TopologyViaLogic.Chapter10.Products
public import TopologyViaLogic.Chapter10.Sums

/-!
# Section 10.5, first part: function spaces

`ScottMap X Y` is the poset of Scott continuous maps between two dcpos (Proposition 10.5.1), and
`funSpace D E` is the system of continuous maps from `D` to `E` with the pointwise topology.
Theorem 10.5.3 says that for spectral algebraic `D` and `E` this is also the compact-open topology,
that it gives a spectral locale, and that this locale is presented by the opens `[x → b]`.
-/

@[expose] public section

open Order TopologicalSpace

universe u v w u₁ v₁

namespace TopologyViaLogic

section ScottMap

variable {X : Type u} {Y : Type v} [Preorder X] [Preorder Y]

/-- The Scott continuous maps from `X` to `Y`, with the pointwise order. -/
abbrev ScottMap (X : Type u) (Y : Type v) [Preorder X] [Preorder Y] :=
  {f : X → Y // UpperScottContinuous f}

theorem ScottMap.monotone_apply (x : X) : Monotone fun f : ScottMap X Y => f.1 x :=
  fun f g h => Pi.le_def.1 (show f.1 ≤ g.1 from h) x

/-- Proposition 10.5.1 (ii): directed joins of Scott continuous maps can be computed pointwise. -/
theorem ScottMap.exists_pointwise (hY : IsDcpo Y) {S : Set (ScottMap X Y)} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) :
    ∃ h : ScottMap X Y, ∀ x, IsLUB ((fun f : ScottMap X Y => f.1 x) '' S) (h.1 x) := by
  have H (x : X) : ∃ y, IsLUB ((fun f : ScottMap X Y => f.1 x) '' S) y :=
    hY _ (hne.image _) (hd.image_of_monotone (ScottMap.monotone_apply x))
  choose h hh using H
  refine ⟨⟨h, fun T hT hdT x hx => ⟨?_, fun y hy => (hh x).2 ?_⟩⟩, hh⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine (hh t).2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (f.2.monotone (hx.1 ht)).trans ((hh x).1 ⟨f, hf, rfl⟩)
  · rintro _ ⟨f, hf, rfl⟩
    refine (f.2 hT hdT hx).2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ((hh t).1 ⟨f, hf, rfl⟩).trans (hy ⟨t, ht, rfl⟩)

theorem ScottMap.isLUB_of_pointwise {S : Set (ScottMap X Y)} {h : ScottMap X Y}
    (H : ∀ x, IsLUB ((fun f : ScottMap X Y => f.1 x) '' S) (h.1 x)) : IsLUB S h :=
  ⟨fun f hf x => (H x).1 ⟨f, hf, rfl⟩, fun g hg x => (H x).2 (by
    rintro _ ⟨f, hf, rfl⟩
    exact hg hf x)⟩

/-- Proposition 10.5.1 (ii): the Scott continuous maps into a dcpo form a dcpo. -/
theorem ScottMap.isDcpo (hY : IsDcpo Y) : IsDcpo (ScottMap X Y) := fun _ hne hd =>
  let ⟨h, hh⟩ := ScottMap.exists_pointwise hY hne hd
  ⟨h, ScottMap.isLUB_of_pointwise hh⟩

/-- Proposition 10.5.1 (ii): `(⨆ S)(x) = ⨆ {f(x) : f ∈ S}`. -/
theorem ScottMap.isLUB_iff (hY : IsDcpo Y) {S : Set (ScottMap X Y)} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) {h : ScottMap X Y} :
    IsLUB S h ↔ ∀ x, IsLUB ((fun f : ScottMap X Y => f.1 x) '' S) (h.1 x) := by
  refine ⟨fun H x => ?_, ScottMap.isLUB_of_pointwise⟩
  obtain ⟨g, hg⟩ := ScottMap.exists_pointwise hY hne hd
  have hg' := ScottMap.isLUB_of_pointwise hg
  exact ⟨fun y hy => ((hg x).1 hy).trans (hg'.2 H.1 x), fun y hy =>
    (H.2 hg'.1 x).trans ((hg x).2 hy)⟩

/-- Proposition 10.5.1 (ii): `(⨆ S)⁻¹(U) = ⋃ {f⁻¹(U) : f ∈ S}` for Scott open `U`. -/
theorem ScottMap.isLUB_mem_iff (hY : IsDcpo Y) {S : Set (ScottMap X Y)} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) {h : ScottMap X Y} (hh : IsLUB S h) {U : Set Y}
    (hU : IsScottOpen U) {x : X} : h.1 x ∈ U ↔ ∃ f ∈ S, f.1 x ∈ U := by
  have hx := (ScottMap.isLUB_iff hY hne hd).1 hh x
  constructor
  · intro hxU
    obtain ⟨_, ⟨f, hf, rfl⟩, hfU⟩ := hU.inacc _ (hne.image _)
      (hd.image_of_monotone (ScottMap.monotone_apply x)) _ hx hxU
    exact ⟨f, hf, hfU⟩
  · rintro ⟨f, hf, hfU⟩
    exact hU.upper (hx.1 ⟨f, hf, rfl⟩) hfU

/-- A constant map. -/
def ScottMap.const (y : Y) : ScottMap X Y :=
  ⟨fun _ => y, fun S hne _ _ _ => by
    rw [hne.image_const]
    exact isLUB_singleton⟩

/-- Proposition 10.5.1 (iii): if `Y` has a least element, so has the function space. -/
theorem ScottMap.isLeast_const {y : Y} (hy : IsBot y) : IsBot (ScottMap.const y : ScottMap X Y) :=
  fun f x => hy (f.1 x)

/-- The composition of Scott continuous maps. -/
def ScottMap.comp {Z : Type w} [Preorder Z] (g : ScottMap Y Z) (f : ScottMap X Y) :
    ScottMap X Z :=
  ⟨g.1 ∘ f.1, fun S hne hd x hx => by
    rw [Set.image_comp]
    exact g.2 (hne.image _) (hd.image_of_monotone f.2.monotone) (f.2 hne hd hx)⟩

/-- Scott continuous maps on an algebraic dcpo are compared on compact elements. -/
theorem ScottMap.le_iff_of_algebraic (hX : IsAlgebraicDcpo X) {f g : ScottMap X Y} :
    f ≤ g ↔ ∀ k, IsCompactElement k → f.1 k ≤ g.1 k := by
  refine ⟨fun h k _ => h k, fun h x => ?_⟩
  refine (f.2 (hX.nonempty x) (hX.directed x) (hX.isLUB x)).2 ?_
  rintro _ ⟨k, hk, rfl⟩
  exact (h k hk.1).trans (g.2.monotone hk.2)

/-- A monotone map on the compact elements extends to a Scott continuous map. -/
theorem ScottMap.exists_extension (hX : IsAlgebraicDcpo X) (hY : IsDcpo Y) {f : Compacts X → Y}
    (hf : Monotone f) : ∃ g : ScottMap X Y, ∀ k, g.1 k.1 ≤ f k ∧ f k ≤ g.1 k.1 := by
  have H (x : X) : ∃ y, IsLUB (f '' {k | k.1 ≤ x}) y := hY _
    (let ⟨k, hk, hkx⟩ := hX.nonempty x; ⟨_, ⟨k, hk⟩, hkx, rfl⟩)
    (DirectedOn.image_of_monotone hf fun k hk l hl =>
      let ⟨m, hm, h1, h2⟩ := hX.directed x k.1 ⟨k.2, hk⟩ l.1 ⟨l.2, hl⟩
      ⟨⟨m, hm.1⟩, hm.2, h1, h2⟩)
  choose g hg using H
  refine ⟨⟨g, fun S hne hd x hx => ⟨?_, fun y hy => (hg x).2 ?_⟩⟩, fun k => ⟨(hg k.1).2 ?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine (hg s).2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact (hg x).1 ⟨k, le_trans hk (hx.1 hs), rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨s, hs, hks⟩ := k.2 S x hne hd hx hk
    exact ((hg s).1 ⟨k, hks, rfl⟩).trans (hy ⟨s, hs, rfl⟩)
  · rintro _ ⟨l, hl, rfl⟩
    exact hf hl
  · exact (hg k.1).1 ⟨k, le_rfl, rfl⟩

end ScottMap

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

section Localic

variable {G : Type w} {R : FreeFrame G → FreeFrame G → Prop} {γ : G → D.Ω}

theorem sat_inf_iff {T : Finset G} {x : D.pt} : D.sat x (T.inf γ) ↔ ∀ g ∈ T, D.sat x (γ g) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact iff_of_true sat_top (by simp)
  | insert g T _ ih => rw [Finset.inf_insert, sat_inf, ih, Finset.forall_mem_insert]

/-- A system with a presentation is localic if its points are the models of the relations. -/
theorem isLocalic_of_points (hγ : IsPresentedBy R γ)
    (hinj : ∀ x y : D.pt, (∀ g, D.sat x (γ g) ↔ D.sat y (γ g)) → x = y)
    (hpt : ∀ φ : G → Prop, Validates R φ → ∃ x : D.pt, ∀ g, D.sat x (γ g) ↔ φ g) :
    D.IsLocalic := by
  refine isLocalic_iff_bijective.2 ⟨fun x y h => hinj x y fun g => by rw [h], fun φ => ?_⟩
  have hv : Validates R fun g => (φ (γ g) : Prop) := by
    intro a b hab
    have key (c : FreeFrame G) :
        φ (FreeFrame.lift γ c) = FreeFrame.lift (fun g => (φ (γ g) : Prop)) c :=
      DFunLike.congr_fun (FreeFrame.hom_ext (h := φ.comp (FreeFrame.lift γ))
        (k := FreeFrame.lift fun g => (φ (γ g) : Prop)) fun g => by
          rw [FreeFrame.lift_of]
          exact congrArg φ (FreeFrame.lift_of γ g)) c
    rw [← key, ← key]
    exact OrderHomClass.mono φ (hγ.1 a b hab)
  obtain ⟨x, hx⟩ := hpt _ hv
  refine ⟨x, DFunLike.ext _ _ fun a => ?_⟩
  obtain ⟨𝒮, rfl⟩ := hγ.eq_sSup a
  rw [map_sSup, map_sSup, Set.image_image, Set.image_image]
  refine congrArg sSup (Set.image_congr fun T _ => ?_)
  rw [map_finset_inf, map_finset_inf]
  exact Finset.inf_congr rfl fun g _ => propext (hx g)

end Localic

theorem Hom.map_spec (f : Hom D E) {x y : D.pt} (h : D.Spec x y) : E.Spec (f.pt x) (f.pt y) :=
  fun b hb => (f.sat_iff y b).1 (h _ ((f.sat_iff x b).2 hb))

/-- The constant map with value `y`. -/
def constHom (hD : D.IsSpatial) (y : E.pt) : Hom D E :=
  homOfSpatial hD (fun _ => y) (fun b => sSup {a | E.sat y b ∧ a = ⊤}) fun x b => by
    rw [sat_sSup]
    exact ⟨fun ⟨_, h, _⟩ => h.1, fun h => ⟨⊤, ⟨h, rfl⟩, sat_top⟩⟩

section FunSpace

/-- The set `[x → b]` of continuous maps. -/
def mapsPt (x : D.pt) (b : E.Ω) : Set (Hom D E) := {f | E.sat (f.pt x) b}

variable (D E) in
/-- The pointwise topology on the continuous maps from `D` to `E`. -/
@[instance_reducible]
def homPointwiseTopology : TopologicalSpace (Hom D E) := generateFrom {W | ∃ x b, W = mapsPt x b}

variable (D E) in
/-- The compact-open topology on the continuous maps from `D` to `E`. -/
@[instance_reducible]
def homCompactOpenTopology : TopologicalSpace (Hom D E) :=
  generateFrom {W | ∃ (C : Set D.pt) (b : E.Ω), D.IsCompactSet C ∧
    W = {f | f.pt '' C ⊆ E.extent b}}

variable (D E) in
/-- The function space `[D → E]`, with the pointwise topology. -/
def funSpace : TopSystem.{max u v u₁ v₁, max u v u₁ v₁} :=
  @ofSpace (Hom D E) (homPointwiseTopology D E)

/-- The open `[x → b]`. -/
def ptOpen (x : D.pt) (b : E.Ω) : (funSpace D E).Ω :=
  letI := homPointwiseTopology D E
  (⟨mapsPt x b, isOpen_generateFrom_of_mem ⟨x, b, rfl⟩⟩ : Opens (Hom D E))

@[simp] theorem sat_ptOpen {f : Hom D E} {x : D.pt} {b : E.Ω} :
    (funSpace D E).sat f (ptOpen x b) ↔ E.sat (f.pt x) b := Iff.rfl

theorem isSpatial_funSpace : (funSpace D E).IsSpatial :=
  letI := homPointwiseTopology D E
  isSpatial_ofSpace _

/-- Every open neighbourhood in the pointwise topology contains a finite meet of neighbourhoods of
given kind, as soon as this holds for the sets `[x → b]`. -/
theorem exists_inf_le_funSpace {G : Type w} {γ : G → (funSpace D E).Ω}
    (h : ∀ x b f, E.sat (f.pt x) b → ∃ T : Finset G, (funSpace D E).sat f (T.inf γ) ∧
      T.inf γ ≤ ptOpen x b) {f : Hom D E} {U : (funSpace D E).Ω} (hf : (funSpace D E).sat f U) :
    ∃ T : Finset G, T.inf γ ≤ U ∧ (funSpace D E).sat f (T.inf γ) := by
  classical
  let _ := homPointwiseTopology D E
  have key (W : Set (Hom D E)) (hW : GenerateOpen {W | ∃ x b, W = mapsPt x b} W) (f : Hom D E)
      (hf : f ∈ W) : ∃ T : Finset G, (∀ g : Hom D E, (funSpace D E).sat g (T.inf γ) → g ∈ W) ∧
        (funSpace D E).sat f (T.inf γ) := by
    induction hW generalizing f with
    | basic W hW =>
      obtain ⟨x, b, rfl⟩ := hW
      obtain ⟨T, h1, h2⟩ := h x b f hf
      exact ⟨T, fun g hg => sat_ptOpen.1 (sat_mono h2 hg), h1⟩
    | univ => exact ⟨∅, fun _ _ => trivial, by rw [Finset.inf_empty]; exact sat_top⟩
    | inter W W' _ _ ih ih' =>
      obtain ⟨T, h1, h2⟩ := ih f hf.1
      obtain ⟨T', h1', h2'⟩ := ih' f hf.2
      refine ⟨T ∪ T', fun g hg => ?_, ?_⟩
      · rw [Finset.inf_union] at hg
        exact ⟨h1 g (sat_inf.1 hg).1, h1' g (sat_inf.1 hg).2⟩
      · rw [Finset.inf_union]
        exact sat_inf.2 ⟨h2, h2'⟩
    | sUnion 𝒲 _ ih =>
      obtain ⟨W, hW, hfW⟩ := hf
      obtain ⟨T, h1, h2⟩ := ih W hW f hfW
      exact ⟨T, fun g hg => ⟨W, hW, h1 g hg⟩, h2⟩
  obtain ⟨T, h1, h2⟩ := key _ (Opens.isOpen (α := Hom D E) U) f hf
  exact ⟨T, isSpatial_funSpace.le_of_forall_sat h1, h2⟩

/-- Proposition 10.5.1 (i): the specialization order of the function space is pointwise. -/
theorem spec_funSpace_iff {f g : Hom D E} :
    (funSpace D E).Spec f g ↔ ∀ x, E.Spec (f.pt x) (g.pt x) := by
  constructor
  · exact fun h x b hb => h (ptOpen x b) hb
  · intro h U hU
    obtain ⟨T, hT, hfT⟩ := exists_inf_le_funSpace (γ := fun p : D.pt × E.Ω => ptOpen p.1 p.2)
      (fun x b f hf => ⟨{(x, b)}, by rwa [Finset.inf_singleton], by rw [Finset.inf_singleton]⟩) hU
    refine sat_mono hT (sat_inf_iff.2 fun p hp => ?_)
    exact h p.1 p.2 (sat_inf_iff.1 hfT p hp)

/-- Proposition 10.5.1 (i), second equivalence. -/
theorem spec_funSpace_iff_le (hD : D.IsSpatial) {f g : Hom D E} :
    (funSpace D E).Spec f g ↔ ∀ b, f.Ω b ≤ g.Ω b :=
  spec_funSpace_iff.trans (hom_le_iff_spec hD).symm

/-- Proposition 10.5.1 (iii): if `E` has a bottom, so has `[D → E]`. -/
theorem IsBottom.funSpace (hD : D.IsSpatial) {y : E.pt} (hy : E.IsBottom y) :
    (TopSystem.funSpace D E).IsBottom (constHom hD y) :=
  isSpatial_funSpace.isBottom_iff.2 fun _ => spec_funSpace_iff.2 fun _ => hy.spec _

/-- Theorem 10.5.3: for spectral algebraic `D` the pointwise and the compact-open topologies on
`[D → E]` coincide. -/
theorem IsSpectralAlgebraic.pointwise_eq_compactOpen (hD : D.IsSpectralAlgebraic) :
    homPointwiseTopology D E = homCompactOpenTopology D E := by
  apply le_antisymm
  · refine le_generateFrom ?_
    rintro _ ⟨C, b, hC, rfl⟩
    let _ := homPointwiseTopology D E
    refine isOpen_iff_forall_mem_open.2 fun f hf => ?_
    have hCb : f.Ω b ∈ D.conj C := fun x hx => (f.sat_iff x b).2 (hf ⟨x, hx, rfl⟩)
    obtain ⟨S, hS, hCS⟩ := isCompactSet_iff_finite.1 hC
      {p | IsCompletelyCoprime p ∧ p ≤ f.Ω b} (by rwa [hD.sSup_coprimes])
    refine ⟨⋂ p : S, mapsPt (hD.localic.coprimePoint (hS p.2).1) b, fun g hg => ?_,
      isOpen_iInter_of_finite fun p => isOpen_generateFrom_of_mem ⟨_, b, rfl⟩,
      Set.mem_iInter.2 fun p => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hxp⟩ := (sat_finsetSup S id).1 (hCS hx)
      have h := Set.mem_iInter.1 hg ⟨p, hp⟩
      have h' := (hD.localic.sat_coprimePoint (hS hp).1).1 ((g.sat_iff _ b).2 h)
      exact (g.sat_iff x b).1 (sat_mono h' hxp)
    · exact (f.sat_iff _ b).1 ((hD.localic.sat_coprimePoint (hS p.2).1).2 (hS p.2).2)
  · refine le_generateFrom ?_
    rintro _ ⟨x, b, rfl⟩
    refine isOpen_generateFrom_of_mem ⟨{x}, b, isCompactSet_of_finite (Set.finite_singleton x), ?_⟩
    ext f
    change _ ↔ f.pt '' {x} ⊆ E.extent b
    rw [Set.image_singleton]
    exact ⟨fun h y hy => hy ▸ h, fun h => h rfl⟩

variable (D E) in
/-- The relations of Theorem 10.5.3. The generator `(x, b)` is `[x → b]`. -/
inductive FunSpaceRel [IsCoherentFrame E.Ω] : FreeFrame (Compacts D.pt × Compacts E.Ω) →
    FreeFrame (Compacts D.pt × Compacts E.Ω) → Prop
  | mono (x y b) (h : x ≤ y) : FunSpaceRel (.of (x, b)) (.of (y, b))
  | lattice (x) {a b} (h : SublatticeRel (fun b : Compacts E.Ω => (x, b)) a b) : FunSpaceRel a b
  | top (x) : FunSpaceRel ⊤ (.of (x, ⊤))

theorem isCoherentRel_funSpaceRel [IsCoherentFrame E.Ω] : IsCoherentRel (FunSpaceRel D E) := by
  rintro _ _ (_ | ⟨_, h⟩ | _)
  exacts [⟨.of _, .of _⟩, isCoherentRel_sublatticeRel _ _ h, ⟨.top, .of _⟩]

/-- The generators of Theorem 10.5.3. -/
def funSpaceGen (p : Compacts D.pt × Compacts E.Ω) : (funSpace D E).Ω := ptOpen p.1.1 p.2.1

@[simp] theorem sat_funSpaceGen {f : Hom D E} {p : Compacts D.pt × Compacts E.Ω} :
    (funSpace D E).sat f (funSpaceGen p) ↔ E.sat (f.pt p.1.1) p.2.1 := Iff.rfl

variable (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)

include hD hE

/-- The models of the relations are the continuous maps. -/
theorem exists_hom_of_validates : haveI := hE.coherent
    ∀ φ : Compacts D.pt × Compacts E.Ω → Prop, Validates (FunSpaceRel D E) φ →
      ∃ f : Hom D E, ∀ p, (funSpace D E).sat f (funSpaceGen p) ↔ φ p := by
  have := hE.coherent
  intro φ hφ
  have H (x : Compacts D.pt) : ∃ y : E.pt, ∀ b : Compacts E.Ω, E.sat y b.1 ↔ φ (x, b) :=
    hE.localic.exists_pt_of_validates (ι := fun b => (x, b))
      (fun a b h => hφ a b (.lattice x h)) (by
        have := hφ _ _ (.top x)
        rw [map_top, FreeFrame.lift_of] at this
        exact this trivial)
  choose f₀ hf₀ using H
  have hmono : Monotone f₀ := fun x y hxy b hb => by
    obtain ⟨k, hk, hkb, hxk⟩ := sat_iff_exists_compact.1 hb
    have := hφ _ _ (.mono x y ⟨k, hk⟩ hxy)
    rw [FreeFrame.lift_of, FreeFrame.lift_of] at this
    exact sat_mono hkb ((hf₀ y ⟨k, hk⟩).2 (this ((hf₀ x ⟨k, hk⟩).1 hxk)))
  obtain ⟨g, hg⟩ := ScottMap.exists_extension hD.isAlgebraicDcpo_pt hE.localic.isDcpo_pt hmono
  obtain ⟨f, hf⟩ := (hD.homEquiv hE).surjective g
  have hf : f.pt = g.1 := congrArg Subtype.val hf
  refine ⟨f, fun p => sat_funSpaceGen.trans ?_⟩
  rw [hf]
  exact Iff.trans ⟨(hg p.1).1 _, (hg p.1).2 _⟩ (hf₀ p.1 p.2)

theorem exists_funSpaceGen_le {f : Hom D E} {U : (funSpace D E).Ω}
    (hf : (funSpace D E).sat f U) : ∃ T : Finset (Compacts D.pt × Compacts E.Ω),
      T.inf funSpaceGen ≤ U ∧ (funSpace D E).sat f (T.inf funSpaceGen) := by
  have := hE.coherent
  refine exists_inf_le_funSpace (fun x b f hf => ?_) hf
  obtain ⟨k, hk, hkb, hxk⟩ := sat_iff_exists_compact.1 hf
  obtain ⟨p, hp, hpf, hxp⟩ := hD.sat_iff.1 ((f.sat_iff x k).2 hxk)
  refine ⟨{(⟨hD.localic.coprimePoint hp, hD.localic.isCompactElement_coprimePoint hp⟩, ⟨k, hk⟩)},
    ?_, ?_⟩
  · rw [Finset.inf_singleton]
    exact (f.sat_iff _ k).1 ((hD.localic.sat_coprimePoint hp).2 hpf)
  · rw [Finset.inf_singleton]
    refine isSpatial_funSpace.le_of_forall_sat fun g hg => ?_
    have hg : E.sat (g.pt (hD.localic.coprimePoint hp)) k := hg
    change E.sat (g.pt x) b
    exact sat_mono hkb ((g.sat_iff x k).1
      (sat_mono ((hD.localic.sat_coprimePoint hp).1 ((g.sat_iff _ k).2 hg)) hxp))

/-- Theorem 10.5.3: the presentation of the function space. -/
theorem isPresentedBy_funSpace : haveI := hE.coherent
    IsPresentedBy (FunSpaceRel D E) funSpaceGen := by
  have := hE.coherent
  refine isPresentedBy_of_points isCoherentRel_funSpaceRel (isSpatial_funSpace.validates ?_)
    (exists_hom_of_validates hD hE) fun U => isSpatial_funSpace.exists_eq_sSup fun f hf =>
      exists_funSpaceGen_le hD hE hf
  rintro f _ _ (⟨x, y, b, hxy⟩ | ⟨x, h⟩ | x)
  · rw [FreeFrame.lift_of, FreeFrame.lift_of]
    exact fun h => f.map_spec hxy _ h
  · exact sat_validates (ι := fun b => (x, b)) (x := f.pt x.1) (fun _ => Iff.rfl) _ _ h
  · rw [FreeFrame.lift_of]
    exact fun _ => sat_top (D := E)

/-- Theorem 10.5.3: the function space is a spectral locale. -/
theorem isSpectral_funSpace : (funSpace D E).IsSpectral := by
  have := hE.coherent
  refine ⟨isLocalic_of_points (isPresentedBy_funSpace hD hE) (fun f g h => ?_)
    (exists_hom_of_validates hD hE),
    (isPresentedBy_funSpace hD hE).isCoherentFrame isCoherentRel_funSpaceRel⟩
  have hle (f g : Hom D E) (h : ∀ p, (funSpace D E).sat f (funSpaceGen p) →
      (funSpace D E).sat g (funSpaceGen p)) : f ≤ g := by
    refine (spec_funSpace_iff_le hD.toIsSpectral.isSpatial).1 fun U hU => ?_
    obtain ⟨T, hT, hfT⟩ := exists_funSpaceGen_le hD hE hU
    exact sat_mono hT (sat_inf_iff.2 fun p hp => h p (sat_inf_iff.1 hfT p hp))
  have h1 := hle f g fun p => (h p).1
  have h2 := hle g f fun p => (h p).2
  refine Hom.ext (funext fun x => ?_) (DFunLike.ext _ _ fun b => (h1 b).antisymm (h2 b))
  exact hE.localic.specPartialOrder.le_antisymm _ _
    ((hom_le_iff_spec hD.toIsSpectral.isSpatial).1 h1 x)
    ((hom_le_iff_spec hD.toIsSpectral.isSpatial).1 h2 x)

/-- The points of `[D → E]` are, as a poset, the Scott continuous maps. -/
noncomputable def funSpaceIso : (funSpace D E).pt ≃o ScottMap D.pt E.pt where
  toEquiv := hD.homEquiv hE
  map_rel_iff' := spec_funSpace_iff.symm

end FunSpace

end TopSystem

end TopologyViaLogic
