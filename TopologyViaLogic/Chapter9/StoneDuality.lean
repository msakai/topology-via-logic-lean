module

public import TopologyViaLogic.Chapter8.FunctionSpace
public import TopologyViaLogic.Chapter9.Coprime

/-!
# Section 9.3, second part: Stone duality for spectral algebraic locales

Spectral algebraic locales correspond to algebraic dcpos with the 2/3 SFP property, and continuous
maps between them to the functions that preserve directed joins (Theorem 9.3.8).
-/

@[expose] public section

open Order TopologicalSpace

universe u v w v₁ u₁

namespace TopologyViaLogic

/-- The 2/3 SFP property of Lemma 9.3.6 (ii): every finite set has a finite complete set of upper
bounds. -/
def TwoThirdsSFP (P : Type u) [Preorder P] : Prop :=
  ∀ S : Finset P, ∃ M : Finset P, (∀ m ∈ M, ∀ s ∈ S, s ≤ m) ∧
    ∀ u, (∀ s ∈ S, s ≤ u) → ∃ m ∈ M, m ≤ u

theorem TwoThirdsSFP.orderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (h : TwoThirdsSFP P) (e : P ≃o Q) : TwoThirdsSFP Q := by
  classical
  intro S
  obtain ⟨M, hM, hM'⟩ := h (S.image e.symm)
  refine ⟨M.image e, fun m hm s hs => ?_, fun u hu => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    exact e.symm_apply_le.1 (hM n hn _ (Finset.mem_image_of_mem _ hs))
  · obtain ⟨m, hm, hmu⟩ := hM' (e.symm u) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      exact e.symm.monotone (hu t ht)
    exact ⟨e m, Finset.mem_image_of_mem _ hm, e.le_symm_apply.1 hmu⟩

namespace TopSystem

attribute [local instance] specPreorder

section PointsSide

/-- Equal topologies give homeomorphic systems. -/
def homeoOfTopologyEq {X : Type u} {t t' : TopologicalSpace X} (h : t = t') :
    Homeo (@ofSpace X t) (@ofSpace X t') := by
  subst h
  exact .refl _

variable {D : TopSystem.{u, v}}

/-- A spatial system is its own spatialization. -/
noncomputable def IsSpatial.homeoSpat (hD : D.IsSpatial) : Homeo D D.spat :=
  (Homeo.ofBijective D.spatMap Function.bijective_id
    ⟨fun _ _ hab => hD.ext fun x =>
      Iff.of_eq (congrArg (fun U : D.spat.Ω => D.spat.sat x U) hab),
      D.spatMap_Ω_surjective⟩).symm

/-- The points of a localic system form a dcpo. -/
theorem IsLocalic.isDcpo_pt (hD : D.IsLocalic) : IsDcpo D.pt := fun _ hne hd =>
  let ⟨x, hx⟩ := hD.exists_isDisjunction hne hd
  ⟨x, hx.isJoin⟩

theorem IsLocalic.isLUB_iff (hD : D.IsLocalic) {S : Set D.pt} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) {x : D.pt} : IsLUB S x ↔ D.IsDisjunction S x :=
  hD.isJoin_iff_isDisjunction hne hd

namespace IsSpectralAlgebraic

variable (hD : D.IsSpectralAlgebraic)

include hD

/-- The points `↑p` below `x` are directed. -/
theorem directedOn_coprimePoints (x : D.pt) :
    DirectedOn (· ≤ ·) {y | ∃ (p : D.Ω) (hp : IsCompletelyCoprime p),
      D.sat x p ∧ hD.localic.coprimePoint hp = y} := by
  rintro _ ⟨p, hp, hxp, rfl⟩ _ ⟨q, hq, hxq, rfl⟩
  obtain ⟨r, hr, hrpq, hxr⟩ := hD.sat_iff.1 (sat_inf.2 ⟨hxp, hxq⟩)
  refine ⟨_, ⟨r, hr, hxr, rfl⟩, ?_, ?_⟩
  · exact (hD.localic.coprimePoint_spec_iff hp).2
      ((hD.localic.sat_coprimePoint hr).2 (hrpq.trans inf_le_left))
  · exact (hD.localic.coprimePoint_spec_iff hq).2
      ((hD.localic.sat_coprimePoint hr).2 (hrpq.trans inf_le_right))

theorem nonempty_coprimePoints (x : D.pt) :
    {y | ∃ (p : D.Ω) (hp : IsCompletelyCoprime p),
      D.sat x p ∧ hD.localic.coprimePoint hp = y}.Nonempty := by
  obtain ⟨p, hp, _, hxp⟩ := hD.sat_iff.1 (sat_top (x := x))
  exact ⟨_, p, hp, hxp, rfl⟩

/-- Every point is the disjunction, hence the join, of the points `↑p` below it. -/
theorem isLUB_coprimePoints (x : D.pt) :
    IsLUB {y | ∃ (p : D.Ω) (hp : IsCompletelyCoprime p),
      D.sat x p ∧ hD.localic.coprimePoint hp = y} x := by
  refine (hD.localic.isLUB_iff (hD.nonempty_coprimePoints x) (hD.directedOn_coprimePoints x)).2
    fun a => ?_
  rw [hD.sat_iff]
  constructor
  · rintro ⟨p, hp, hpa, hxp⟩
    exact ⟨_, ⟨p, hp, hxp, rfl⟩, (hD.localic.sat_coprimePoint hp).2 hpa⟩
  · rintro ⟨_, ⟨p, hp, hxp, rfl⟩, h⟩
    exact ⟨p, hp, (hD.localic.sat_coprimePoint hp).1 h, hxp⟩

/-- Lemma 9.3.6 (i): the compact points are precisely the points `↑p`. (Equality of points is
expressed by the opens they satisfy.) -/
theorem isCompactElement_pt_iff {x : D.pt} :
    IsCompactElement x ↔ ∃ p, IsCompletelyCoprime p ∧ ∀ a, D.sat x a ↔ p ≤ a := by
  constructor
  · intro h
    obtain ⟨_, ⟨p, hp, hxp, rfl⟩, hx⟩ := h _ x (hD.nonempty_coprimePoints x)
      (hD.directedOn_coprimePoints x) (hD.isLUB_coprimePoints x) le_rfl
    exact ⟨p, hp, fun a => ⟨fun ha => (hD.localic.sat_coprimePoint hp).1 (hx a ha),
      fun ha => sat_mono ha hxp⟩⟩
  · rintro ⟨p, hp, h⟩
    exact hD.localic.isCompactElement_of_extent (a := p) fun y =>
      ⟨fun hy a ha => sat_mono ((h a).1 ha) hy, fun hy => hy p ((h p).2 le_rfl)⟩

/-- Lemma 9.3.6 (i): the points form an algebraic dcpo. -/
theorem isAlgebraicDcpo_pt : IsAlgebraicDcpo D.pt := by
  have hsub (x : D.pt) : {y | ∃ (p : D.Ω) (hp : IsCompletelyCoprime p),
      D.sat x p ∧ hD.localic.coprimePoint hp = y} ⊆ compactsBelow x := by
    rintro _ ⟨p, hp, hxp, rfl⟩
    exact ⟨hD.localic.isCompactElement_coprimePoint hp,
      (hD.localic.coprimePoint_spec_iff hp).2 hxp⟩
  refine ⟨hD.localic.isDcpo_pt, fun x => (hD.nonempty_coprimePoints x).mono (hsub x),
    fun x k hk l hl => ?_, fun x => ⟨fun k hk => hk.2, fun y hy =>
      (hD.isLUB_coprimePoints x).2 fun z hz => hy (hsub x hz)⟩⟩
  obtain ⟨y, hy, hky⟩ := hk.1 _ x (hD.nonempty_coprimePoints x) (hD.directedOn_coprimePoints x)
    (hD.isLUB_coprimePoints x) hk.2
  obtain ⟨z, hz, hlz⟩ := hl.1 _ x (hD.nonempty_coprimePoints x) (hD.directedOn_coprimePoints x)
    (hD.isLUB_coprimePoints x) hl.2
  obtain ⟨w, hw, hyw, hzw⟩ := hD.directedOn_coprimePoints x y hy z hz
  exact ⟨w, hsub x hw, hky.trans hyw, hlz.trans hzw⟩

/-- Lemma 9.3.6 (i): the order reversing correspondence between compact coprime opens and compact
points. -/
noncomputable def compactPointEquiv :
    {p : D.Ω // IsCompletelyCoprime p}ᵒᵈ ≃o Compacts D.pt where
  toFun p := ⟨hD.localic.coprimePoint p.ofDual.2, hD.localic.isCompactElement_coprimePoint _⟩
  invFun x := OrderDual.toDual ⟨(hD.isCompactElement_pt_iff.1 x.2).choose,
    (hD.isCompactElement_pt_iff.1 x.2).choose_spec.1⟩
  left_inv p := by
    have h := (hD.isCompactElement_pt_iff.1
      (hD.localic.isCompactElement_coprimePoint p.ofDual.2)).choose_spec.2
    refine congrArg OrderDual.toDual (Subtype.ext (le_antisymm ?_ ?_))
    · exact (h _).1 ((hD.localic.sat_coprimePoint p.ofDual.2).2 le_rfl)
    · exact (hD.localic.sat_coprimePoint p.ofDual.2).1 ((h _).2 le_rfl)
  right_inv x := by
    have h := (hD.isCompactElement_pt_iff.1 x.2).choose_spec
    refine Subtype.ext ((isLocalic_iff_bijective.1 hD.localic).1 (DFunLike.ext _ _ fun a => ?_))
    exact propext ((hD.localic.sat_coprimePoint h.1).trans (h.2 a).symm)
  map_rel_iff' {p q} := (hD.localic.coprimePoint_spec_iff p.ofDual.2).trans
    (hD.localic.sat_coprimePoint q.ofDual.2)

/-- Lemma 9.3.6 (ii): the compact points have the 2/3 SFP property. -/
theorem twoThirdsSFP : TwoThirdsSFP (Compacts D.pt) := by
  classical
  have := hD.coherent
  intro S
  have hc (x : Compacts D.pt) := (hD.isCompactElement_pt_iff.1 x.2).choose_spec
  set π : Compacts D.pt → D.Ω := fun x => (hD.isCompactElement_pt_iff.1 x.2).choose
  have hle (x y : Compacts D.pt) : x ≤ y ↔ D.sat y.1 (π x) :=
    ⟨fun h => h _ (((hc x).2 _).2 le_rfl), fun h a ha => sat_mono (((hc x).2 a).1 ha) h⟩
  obtain ⟨T, hT, h⟩ := hD.exists_coprimes (S.inf π)
    (Finset.inf_induction (p := IsCompactElement) IsCoherentFrame.top_compact
      (fun a ha b hb => IsCoherentFrame.inf_compact a b ha hb) fun x _ => (hc x).1.compact)
  refine ⟨T.attach.image fun p => ⟨hD.localic.coprimePoint (hT p.1 p.2),
    hD.localic.isCompactElement_coprimePoint _⟩, fun m hm s hs => ?_, fun y hy => ?_⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hm
    refine (hle _ _).2 ((hD.localic.sat_coprimePoint (hT p.1 p.2)).2 ?_)
    exact (Finset.le_sup (f := id) p.2).trans (h.le.trans (Finset.inf_le hs))
  · have : D.sat y.1 (T.sup id) := by
      rw [h]
      exact ((hc y).2 _).2 (Finset.le_inf fun s hs => ((hc y).2 _).1 ((hle s y).1 (hy s hs)))
    obtain ⟨p, hp, hyp⟩ := (sat_finsetSup T id).1 this
    exact ⟨_, Finset.mem_image.2 ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩,
      (hD.localic.coprimePoint_spec_iff (hT p hp)).2 hyp⟩

/-- Lemma 9.3.6 (iii): the topology is the Scott topology on the points. -/
theorem isOpen_pt_iff {U : Set D.pt} : IsOpen U ↔ IsScottOpen U := by
  constructor
  · rintro ⟨a, rfl⟩
    exact hD.localic.isScottOpen_extent a
  · intro hU
    refine ⟨sSup {p | IsCompletelyCoprime p ∧ D.extent p ⊆ U}, Set.ext fun x => ?_⟩
    rw [mem_extent, sat_sSup]
    constructor
    · rintro ⟨p, ⟨_, hp⟩, hx⟩
      exact hp hx
    · intro hx
      obtain ⟨_, ⟨p, hp, hxp, rfl⟩, hy⟩ := hU.inacc _ (hD.nonempty_coprimePoints x)
        (hD.directedOn_coprimePoints x) x (hD.isLUB_coprimePoints x) hx
      exact ⟨p, ⟨hp, fun z hz => hU.upper ((hD.localic.coprimePoint_spec_iff hp).2 hz) hy⟩, hxp⟩

theorem topology_eq_scott :
    instTopologicalSpacePt D = Topology.scott D.pt Set.univ :=
  TopologicalSpace.ext_iff.2 fun _ => hD.isOpen_pt_iff.trans isOpen_scott_iff.symm

/-- Theorem 9.3.8, one half: a spectral algebraic locale is the dcpo of its points with the Scott
topology. -/
noncomputable def homeoScott : Homeo D (scottSystem D.pt) :=
  hD.toIsSpectral.isSpatial.homeoSpat.trans (homeoOfTopologyEq hD.topology_eq_scott)

end IsSpectralAlgebraic

end PointsSide

section ScottSide

variable {X : Type u}

/-- The open `↑k` of a compact element. -/
def compactOpen [Preorder X] (k : Compacts X) : (scottSystem X).Ω :=
  letI := Topology.scott X Set.univ
  (⟨Set.Ici k.1, isOpen_scott_iff.2 (isCompactElement_iff_isScottOpen.1 k.2)⟩ : Opens X)

section Preorder

variable [Preorder X]

@[simp] theorem sat_compactOpen {k : Compacts X} {x : X} :
    (scottSystem X).sat x (compactOpen k) ↔ k.1 ≤ x := Iff.rfl

theorem scottSystem_isSpatial : (scottSystem X).IsSpatial :=
  letI := Topology.scott X Set.univ
  isSpatial_ofSpace X

theorem isScottOpen_extent_scottSystem (U : (scottSystem X).Ω) :
    IsScottOpen {x : X | (scottSystem X).sat x U} :=
  letI := Topology.scott X Set.univ
  isOpen_scott_iff.1 (Opens.isOpen (α := X) U)

theorem compactOpen_le_iff {k : Compacts X} {U : (scottSystem X).Ω} :
    compactOpen k ≤ U ↔ (scottSystem X).sat k.1 U :=
  ⟨fun h => sat_mono (D := scottSystem X) h (sat_compactOpen.2 le_rfl), fun h =>
    scottSystem_isSpatial.le_of_forall_sat fun _ hx =>
      (isScottOpen_extent_scottSystem U).upper (sat_compactOpen.1 hx) h⟩

theorem isCompletelyCoprime_compactOpen (k : Compacts X) :
    IsCompletelyCoprime (compactOpen k) := by
  intro S hS
  obtain ⟨s, hs, h⟩ := (sat_sSup (D := scottSystem X) S).1 (compactOpen_le_iff.1 hS)
  exact ⟨s, hs, compactOpen_le_iff.2 h⟩

variable (hX : IsAlgebraicDcpo X)

include hX

/-- In an algebraic dcpo, the sets `↑k` for compact `k` are a basis of the Scott topology. -/
theorem _root_.TopologyViaLogic.IsAlgebraicDcpo.sat_scottSystem_iff {x : X}
    {U : (scottSystem X).Ω} : (scottSystem X).sat x U ↔
      ∃ k : Compacts X, k.1 ≤ x ∧ (scottSystem X).sat k.1 U := by
  constructor
  · intro h
    obtain ⟨k, hk, hkU⟩ := (isScottOpen_extent_scottSystem U).inacc _ (hX.nonempty x)
      (hX.directed x) x (hX.isLUB x) h
    exact ⟨⟨k, hk.1⟩, hk.2, hkU⟩
  · exact fun ⟨k, hk, h⟩ => (isScottOpen_extent_scottSystem U).upper hk h

theorem _root_.TopologyViaLogic.IsAlgebraicDcpo.eq_sSup_compactOpen (U : (scottSystem X).Ω) :
    sSup (compactOpen '' {k | compactOpen k ≤ U}) = U := by
  refine le_antisymm (sSup_le ?_) (scottSystem_isSpatial.le_of_forall_sat fun x hx => ?_)
  · rintro _ ⟨k, hk, rfl⟩
    exact hk
  · obtain ⟨k, hk, hkU⟩ := hX.sat_scottSystem_iff.1 hx
    exact (sat_sSup (D := scottSystem X) _).2
      ⟨_, ⟨k, compactOpen_le_iff.2 hkU, rfl⟩, sat_compactOpen.2 hk⟩

/-- The compact coprime opens of an algebraic dcpo are the sets `↑k`. -/
theorem _root_.TopologyViaLogic.IsAlgebraicDcpo.isCompletelyCoprime_iff
    {U : (scottSystem X).Ω} : IsCompletelyCoprime U ↔ ∃ k, compactOpen k = U := by
  constructor
  · intro h
    obtain ⟨_, ⟨k, hk, rfl⟩, hU⟩ := h _ (hX.eq_sSup_compactOpen U).ge
    exact ⟨k, le_antisymm hk hU⟩
  · rintro ⟨k, rfl⟩
    exact isCompletelyCoprime_compactOpen k

end Preorder

variable [PartialOrder X] (hX : IsAlgebraicDcpo X)

include hX

/-- An algebraic dcpo is sober in its Scott topology. No SFP property is needed for this. -/
theorem _root_.TopologyViaLogic.IsAlgebraicDcpo.isLocalic : (scottSystem X).IsLocalic := by
  have hinj (x y : X) (h : (scottSystem X).sat x = (scottSystem X).sat y) : x = y :=
    le_antisymm (spec_scottSystem_iff.1 fun a ha => h ▸ ha)
      (spec_scottSystem_iff.1 fun a ha => h ▸ ha)
  rw [isLocalic_iff_bijective]
  constructor
  · exact fun x y h => hinj x y h
  · intro φ
    let S : Set X := {x | ∃ k : Compacts X, k.1 = x ∧ φ (compactOpen k)}
    have key (U : (scottSystem X).Ω) : φ U ↔
        ∃ k : Compacts X, compactOpen k ≤ U ∧ φ (compactOpen k) := by
      conv_lhs => rw [← hX.eq_sSup_compactOpen U, map_sSup, Set.image_image]
      rw [sSup_Prop_eq]
      exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, h⟩ => ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ => ⟨_, ⟨k, hk, rfl⟩, h⟩⟩
    have hne : S.Nonempty := by
      obtain ⟨k, _, hk⟩ := (key ⊤).1 (by simp)
      exact ⟨_, k, rfl, hk⟩
    have hd : DirectedOn (· ≤ ·) S := by
      rintro _ ⟨k, rfl, hk⟩ _ ⟨l, rfl, hl⟩
      obtain ⟨m, hm, hφ⟩ := (key (compactOpen k ⊓ compactOpen l)).1 (by
        rw [map_inf]; exact ⟨hk, hl⟩)
      have := (sat_inf (D := scottSystem X)).1 (compactOpen_le_iff.1 hm)
      exact ⟨_, ⟨m, rfl, hφ⟩, this.1, this.2⟩
    obtain ⟨x, hx⟩ := hX.dcpo S hne hd
    refine ⟨x, DFunLike.ext _ _ fun U => propext ?_⟩
    rw [key U]
    constructor
    · intro h
      obtain ⟨_, ⟨k, rfl, hk⟩, hkU⟩ :=
        (isScottOpen_extent_scottSystem U).inacc S hne hd x hx h
      exact ⟨k, compactOpen_le_iff.2 hkU, hk⟩
    · rintro ⟨k, hkU, hk⟩
      exact (isScottOpen_extent_scottSystem U).upper (hx.1 ⟨k, rfl, hk⟩)
        (compactOpen_le_iff.1 hkU)

/-- Lemma 9.3.7, for an algebraic dcpo in place of `Idl(P)`. -/
theorem _root_.TopologyViaLogic.IsAlgebraicDcpo.isSpectralAlgebraic
    (h : TwoThirdsSFP (Compacts X)) : (scottSystem X).IsSpectralAlgebraic := by
  classical
  have hinf (S : Finset (Compacts X)) : ∃ T : Finset (scottSystem X).Ω,
      (∀ p ∈ T, IsCompletelyCoprime p) ∧ T.sup id = S.inf compactOpen := by
    obtain ⟨M, hM, hM'⟩ := h S
    refine ⟨M.image compactOpen, fun p hp => ?_, le_antisymm ?_ ?_⟩
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hp
      exact isCompletelyCoprime_compactOpen m
    · refine Finset.sup_le fun p hp => Finset.le_inf fun s hs => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
      exact compactOpen_le_iff.2 (hM m hm s hs)
    · conv_lhs => rw [← hX.eq_sSup_compactOpen (S.inf compactOpen)]
      refine sSup_le ?_
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨m, hm, hmk⟩ := hM' k fun s hs =>
        sat_compactOpen.1 (compactOpen_le_iff.1 (hk.trans (Finset.inf_le hs)))
      exact (compactOpen_le_iff.2 (sat_compactOpen.2 hmk)).trans
        (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hm))
  refine isSpectralAlgebraic_of_coprimes hX.isLocalic (fun U => ?_) (by simpa using hinf ∅) ?_
  · refine le_antisymm (sSup_le fun p hp => hp.2) ?_
    conv_lhs => rw [← hX.eq_sSup_compactOpen U]
    refine sSup_le_sSup ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨isCompletelyCoprime_compactOpen k, hk⟩
  · intro p q hp hq
    obtain ⟨k, rfl⟩ := hX.isCompletelyCoprime_iff.1 hp
    obtain ⟨l, rfl⟩ := hX.isCompletelyCoprime_iff.1 hq
    simpa using hinf {k, l}

omit hX [PartialOrder X] in
/-- `P` is the poset of compact elements of `Idl(P)`. -/
noncomputable def compactsIdealIsoPoset (P : Type u) [PartialOrder P] :
    P ≃o Compacts (Ideal P) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x => (⟨Ideal.principal x, isCompactElement_principal x⟩ : Compacts (Ideal P)))
    fun _ _ => principal_le_principal_iff) fun ⟨_, hI⟩ => by
      obtain ⟨x, rfl⟩ := isCompactElement_ideal_iff.1 hI
      exact ⟨x, rfl⟩

omit hX [PartialOrder X] in
/-- Lemma 9.3.7. -/
theorem isSpectralAlgebraic_ideal {P : Type u} [PartialOrder P] (h : TwoThirdsSFP P) :
    (scottSystem (Ideal P)).IsSpectralAlgebraic :=
  (isAlgebraicDcpo_ideal P).isSpectralAlgebraic (h.orderIso (compactsIdealIsoPoset P))

end ScottSide

section Duality

/-- The points of a localic system, partially ordered by specialization. -/
abbrev IsLocalic.specPartialOrder {D : TopSystem.{u, v}} (hD : D.IsLocalic) :
    PartialOrder D.pt where
  __ := D.specPreorder
  le_antisymm _ _ h h' := (isLocalic_iff_bijective.1 hD).1
    (DFunLike.ext _ _ fun a => propext ⟨h a, h' a⟩)

/-- Theorem 9.3.8, Stone duality for spectral algebraic locales, on objects: they are precisely
the algebraic dcpos with the 2/3 SFP property under their Scott topologies. (In the other
direction, `spec_scottSystem_iff` recovers the order of `X` from the system.) -/
theorem isSpectralAlgebraic_iff_exists {D : TopSystem.{u, u}} : D.IsSpectralAlgebraic ↔
    ∃ (X : Type u) (_ : PartialOrder X), IsAlgebraicDcpo X ∧ TwoThirdsSFP (Compacts X) ∧
      Nonempty (Homeo D (scottSystem X)) := by
  constructor
  · intro hD
    exact ⟨D.pt, hD.localic.specPartialOrder, hD.isAlgebraicDcpo_pt, hD.twoThirdsSFP,
      ⟨hD.homeoScott⟩⟩
  · rintro ⟨X, _, hX, hS, ⟨h⟩⟩
    exact (hX.isSpectralAlgebraic hS).of_homeo h

/-- Theorem 9.3.8 on morphisms: continuous maps correspond to the functions on points that
preserve directed joins. -/
noncomputable def IsSpectralAlgebraic.homEquiv {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}
    (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic) :
    Hom D E ≃ {f : D.pt → E.pt // UpperScottContinuous f} :=
  .ofBijective (fun f => ⟨f.pt, fun S hne hd x hx =>
    (((hD.localic.isLUB_iff hne hd).1 hx).image f).isJoin⟩) <| by
    constructor
    · intro f g h
      have hpt : f.pt = g.pt := congrArg Subtype.val h
      refine Hom.ext hpt (DFunLike.ext _ _ fun b => ?_)
      refine hD.toIsSpectral.isSpatial.ext fun x => ?_
      rw [f.sat_iff, g.sat_iff, hpt]
    · rintro ⟨f, hf⟩
      have hop (b : E.Ω) : ∃ a : D.Ω, ∀ x, D.sat x a ↔ E.sat (f x) b := by
        have hb := hE.localic.isScottOpen_extent b
        have : IsScottOpen (f ⁻¹' E.extent b) :=
          { upper := hb.upper.preimage hf.monotone
            inacc := fun S hne hd x hx h => by
              obtain ⟨_, ⟨y, hy, rfl⟩, hyb⟩ := hb.inacc _ (hne.image f)
                (hd.image_of_monotone hf.monotone) _ (hf hne hd hx) h
              exact ⟨y, hy, hyb⟩ }
        obtain ⟨a, ha⟩ := hD.isOpen_pt_iff.2 this
        exact ⟨a, fun x => Set.ext_iff.1 ha x⟩
      choose φ hφ using hop
      exact ⟨homOfSpatial hD.toIsSpectral.isSpatial f φ fun x b => hφ b x, rfl⟩

/-- The same for preorders with their Scott topologies. -/
def scottHomEquiv (X : Type u) (Y : Type w) [Preorder X] [Preorder Y] :
    Hom (scottSystem X) (scottSystem Y) ≃ {f : X → Y // UpperScottContinuous f} :=
  letI := Topology.scott X Set.univ
  letI := Topology.scott Y Set.univ
  (homSpaceEquiv X Y).trans
    { toFun := fun f => ⟨f, fun S hne hd x hx => continuous_scott_iff.1 f.continuous S hne hd x hx⟩
      invFun := fun f => ⟨f.1, continuous_scott_iff.2 fun _ hne hd _ hx => f.2 hne hd hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Duality

end TopSystem

end TopologyViaLogic
