module

public import Mathlib.Basic.Finite.Sum
public import TopologyViaLogic.Chapter10.Bilimit
public import TopologyViaLogic.Chapter10.DomainEquations

/-!
# Chapter 10, Exercises 12 and 13: strongly algebraic locales as bilimits of finite locales

A finite MUB-closed set `M` of compact points gives a reflective embedding of the finite locale
`M` into the locale: the embedding is the inclusion and the reflector is the function `e` of Lemma
10.6.2. A family of such sets that is monotone and exhausts the compact points gives a bilimit. For
the family of all finite MUB-closed sets this is Exercise 13, and for the closures of the initial
segments of an enumeration of the compact points it is Exercise 12.

As an application we show that strongly algebraic locales are closed under lifting, products, and
disjoint and separated sums. With the closure under coalesced sums, which is shown directly with
MUB-closures, this is the last part of Exercise 6.

Exercise 13 also mentions bilimits over filtered categories. We only treat directed sets.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ w

namespace TopologyViaLogic

open TopSystem

/-- Bilimits can be transported along homeomorphisms. -/
theorem IsBilimit.of_homeo {ι : Type w} [Preorder ι] {S : EPSystem.{u, v} ι}
    {T : TopSystem.{u₁, v₁}} {T' : TopSystem} {j : ∀ i, Hom (S.obj i) T}
    {q : ∀ i, Hom T (S.obj i)} (h : IsBilimit S j q) (e : Homeo T' T) :
    IsBilimit S (fun i => j i ⨾ e.inv) (fun i => e.hom ⨾ q i) where
  isEP i := (h.isEP i).trans e.symm.isEP
  emb_comp hik := by rw [← Hom.andThen_assoc, h.emb_comp hik]
  proj_comp hik := by rw [Hom.andThen_assoc, h.proj_comp hik]
  join := by
    have := (h.join.andThen_left e.hom).andThen_right e.inv
    exact fun b => (DFunLike.congr_fun (congrArg Hom.Ω e.hom_inv) b).symm.trans (this b)

/-- A countable bilimit of second countable systems is second countable. -/
theorem IsBilimit.isSecondCountable {ι : Type w} [Preorder ι] [Countable ι]
    {S : EPSystem.{u, v} ι} {T : TopSystem.{u₁, v₁}} {j : ∀ i, Hom (S.obj i) T}
    {q : ∀ i, Hom T (S.obj i)} (h : IsBilimit S j q) (hS : ∀ i, (S.obj i).IsSecondCountable) :
    T.IsSecondCountable := by
  choose B hB hB' using hS
  refine ⟨⋃ i, (q i).Ω '' B i, Set.countable_iUnion fun i => (hB i).image _, fun U => ?_⟩
  refine ⟨{b ∈ ⋃ i, (q i).Ω '' B i | b ≤ U}, Set.sep_subset _ _, le_antisymm
    (sSup_le fun b hb => hb.2) ?_⟩
  conv_lhs => rw [show U = ⨆ i, (q i).Ω ((j i).Ω U) from h.join U]
  refine iSup_le fun i => ?_
  obtain ⟨C, hC, hCU⟩ := hB' i ((j i).Ω U)
  rw [← hCU, map_sSup]
  refine sSup_le ?_
  rintro _ ⟨c, hc, rfl⟩
  exact le_sSup ⟨Set.mem_iUnion.2 ⟨i, c, hC hc, rfl⟩,
    ((h.isEP i).Ω_adjoint _ _).2 ((le_sSup hc).trans hCU.le)⟩

section Idempotents

variable {ι : Type w} [Preorder ι] {T : TopSystem.{u₁, v₁}} {A : ι → TopSystem.{u, v}}
  {j : ∀ i, Hom (A i) T} {q : ∀ i, Hom T (A i)} (hjq : ∀ i, IsEP (j i) (q i))
  (hm : Monotone fun i => q i ⨾ j i) (hT : T.IsLocalic)

include hjq hm hT

theorem emb_andThen_idem {i k : ι} (h : i ≤ k) : j i ⨾ (q k ⨾ j k) = j i :=
  hT.hom_antisymm (Hom.andThen_mono (le_refl (j i)) (hjq k).proj_emb) <| by
    have h1 : j i ⨾ (q i ⨾ j i) = j i := congrArg (· ⨾ j i) (hjq i).emb_proj
    exact h1.ge.trans (Hom.andThen_mono (le_refl (j i)) (hm h))

theorem idem_andThen_proj {i k : ι} (h : i ≤ k) : (q k ⨾ j k) ⨾ q i = q i :=
  (hT.of_retract (hjq i).emb_proj).hom_antisymm
    (Hom.andThen_mono (hjq k).proj_emb (le_refl (q i))) <| by
      have h1 : (q i ⨾ j i) ⨾ q i = q i := congrArg (q i ⨾ ·) (hjq i).emb_proj
      exact h1.ge.trans (Hom.andThen_mono (hm h) (le_refl (q i)))

/-- A monotone family of reflective embeddings in a locale `T` gives a system; see Exercise 16 for
the correspondence between reflective embeddings and idempotent maps below the identity. -/
def EPSystem.ofEmbeddings : EPSystem.{u, v} ι where
  obj := A
  proj {i k} _ := j k ⨾ q i
  proj_refl i := (hjq i).emb_proj
  proj_trans {i k l} h h' := (congrArg (j l ⨾ ·) (idem_andThen_proj hjq hm hT h)).symm
  emb {i k} _ := j i ⨾ q k
  emb_trans {i k l} h h' := (congrArg (· ⨾ q l) (emb_andThen_idem hjq hm hT h)).symm
  isEP {i k} h :=
    { emb_proj := (congrArg (· ⨾ q i) (emb_andThen_idem hjq hm hT h)).trans (hjq i).emb_proj
      proj_emb := by
        have h1 := Hom.andThen_mono (Hom.andThen_mono (le_refl (j k)) (hjq i).proj_emb)
          (le_refl (q k))
        exact h1.trans (hjq k).emb_proj.le }

/-- If the join of the corresponding idempotents is the identity, then `T` is the bilimit. -/
theorem isBilimit_ofEmbeddings (hJ : IsHomJoin (fun i => q i ⨾ j i) (Hom.id T)) :
    IsBilimit (EPSystem.ofEmbeddings hjq hm hT) j q where
  isEP := hjq
  emb_comp h := emb_andThen_idem hjq hm hT h
  proj_comp h := idem_andThen_proj hjq hm hT h
  join := hJ

end Idempotents

section Finite

variable {X : Type u} [PartialOrder X]

theorem isLocalic_scottSystem_of_finite [Finite X] : (scottSystem X).IsLocalic :=
  isAlgebraicDcpo_of_finite.isLocalic

/-- A monotone map between finite posets is continuous. -/
def finiteMap {Y : Type v} [PartialOrder Y] [Finite X] (f : X → Y) (hf : Monotone f) :
    Hom (scottSystem X) (scottSystem Y) :=
  (scottHomEquiv X Y).symm ⟨f, upperScottContinuous_iff_monotone.2 hf⟩

theorem scott_hom_ext {E : TopSystem.{u₁, v₁}} {f g : Hom (scottSystem X) E}
    (h : ∀ x : X, f.pt x = g.pt x) : f = g := scottSystem_isSpatial.hom_ext h

theorem scott_hom_le {Y : Type v} [PartialOrder Y] {f g : Hom (scottSystem X) (scottSystem Y)}
    (h : ∀ x : X, @LE.le Y _ (f.pt x) (g.pt x)) : f ≤ g :=
  (hom_le_iff_spec scottSystem_isSpatial).2 fun x => spec_scottSystem_iff.2 (h x)

end Finite

section System

variable {X : Type u} [PartialOrder X] (hX : IsCoherentAlgebraic X) {ι : Type w}
  {M : ι → Set X} (hM : ∀ i, IsMubClosed (M i)) (hf : ∀ i, (M i).Finite)

/-- The greatest element of `M i` below `x`. -/
noncomputable def finiteProj (i : ι) (x : X) : M i :=
  ⟨(mubMap hX (hM i)).1 x, (isGreatest_mubMap hX (hM i) (hf i) x).1.1⟩

theorem le_finiteProj_iff {i : ι} {m : M i} {x : X} : m ≤ finiteProj hX hM hf i x ↔ m.1 ≤ x :=
  ⟨fun h => le_trans (Subtype.coe_le_coe.2 h) (isGreatest_mubMap hX (hM i) (hf i) x).1.2,
    fun h => Subtype.coe_le_coe.1 ((isGreatest_mubMap hX (hM i) (hf i) x).2 ⟨m.2, h⟩)⟩

theorem finiteProj_le (i : ι) (x : X) : (finiteProj hX hM hf i x).1 ≤ x :=
  (le_finiteProj_iff hX hM hf).1 le_rfl

theorem finiteProj_coe {i : ι} (m : M i) : finiteProj hX hM hf i m.1 = m :=
  le_antisymm (Subtype.coe_le_coe.1 (finiteProj_le hX hM hf i m.1))
    ((le_finiteProj_iff hX hM hf).2 le_rfl)

theorem finiteProj_mono (i : ι) : Monotone (finiteProj hX hM hf i) := fun x _ h =>
  (le_finiteProj_iff hX hM hf).2 ((finiteProj_le hX hM hf i x).trans h)

theorem finiteProj_finiteProj {i k : ι} (h : M i ⊆ M k) (x : X) :
    finiteProj hX hM hf i (finiteProj hX hM hf k x).1 = finiteProj hX hM hf i x := by
  refine eq_of_forall_le_iff fun m => ?_
  rw [le_finiteProj_iff, le_finiteProj_iff]
  exact le_finiteProj_iff hX hM hf (m := ⟨m.1, h m.2⟩)

theorem upperScottContinuous_finiteProj (i : ι) :
    UpperScottContinuous (finiteProj hX hM hf i) := fun S hne hd x hx => by
  refine ⟨?_, fun y hy => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact finiteProj_mono hX hM hf i (hx.1 hs)
  · obtain ⟨s, hs, h⟩ := (hM i).compact _ (finiteProj hX hM hf i x).2 S x hne hd hx
      (finiteProj_le hX hM hf i x)
    exact ((le_finiteProj_iff hX hM hf).2 h).trans (hy ⟨s, hs, rfl⟩)

/-- The embedding of a finite MUB-closed set. -/
def finiteEmb (i : ι) : Hom (scottSystem (M i)) (scottSystem X) :=
  haveI : Finite (M i) := hf i
  finiteMap (fun m : M i => m.1) fun _ _ h => h

/-- The projection to a finite MUB-closed set. -/
noncomputable def finitePr (i : ι) : Hom (scottSystem X) (scottSystem (M i)) :=
  (scottHomEquiv X (M i)).symm ⟨_, upperScottContinuous_finiteProj hX hM hf i⟩

variable [Preorder ι] (hmono : Monotone M)

/-- The system of finite locales given by a monotone family of finite MUB-closed sets. -/
noncomputable def finiteSystem : EPSystem.{u, u} ι :=
  haveI (i : ι) : Finite (M i) := hf i
  { obj := fun i => scottSystem (M i)
    proj := fun {i k} _ => finiteMap (fun m : M k => finiteProj hX hM hf i m.1)
      fun _ _ h => finiteProj_mono hX hM hf i h
    proj_refl := fun _ => scott_hom_ext fun m => finiteProj_coe hX hM hf m
    proj_trans := fun h _ => scott_hom_ext fun m =>
      (finiteProj_finiteProj hX hM hf (hmono h) m.1).symm
    emb := fun {i k} h => finiteMap (fun m : M i => (⟨m.1, hmono h m.2⟩ : M k)) fun _ _ h => h
    emb_trans := fun _ _ => scott_hom_ext fun _ => rfl
    isEP := fun {i _} _ =>
      ⟨scott_hom_ext fun m => finiteProj_coe hX hM hf m,
        scott_hom_le fun m => finiteProj_le hX hM hf i m.1⟩ }

/-- Exercises 12 and 13: if the sets `M i` exhaust the compact elements, the locale is the bilimit
of the finite locales `M i`. -/
theorem isBilimit_finiteSystem (hc : ∀ k : X, IsCompactElement k → ∃ i, k ∈ M i) :
    IsBilimit (finiteSystem hX hM hf hmono) (finiteEmb hf) (finitePr hX hM hf) where
  isEP i := ⟨scott_hom_ext fun m => finiteProj_coe hX hM hf m,
    scott_hom_le fun x => finiteProj_le hX hM hf i x⟩
  emb_comp _ := scott_hom_ext fun _ => rfl
  proj_comp h := scott_hom_ext fun x => finiteProj_finiteProj hX hM hf (hmono h) x
  join := scottSystem_isSpatial.isHomJoin fun x U => by
    change (scottSystem X).sat x U ↔ ∃ i, (scottSystem X).sat (finiteProj hX hM hf i x).1 U
    constructor
    · intro h
      obtain ⟨k, hkx, hk⟩ := hX.toIsAlgebraicDcpo.sat_scottSystem_iff.1 h
      obtain ⟨i, hi⟩ := hc k.1 k.2
      exact ⟨i, (isScottOpen_extent_scottSystem U).upper
        ((le_finiteProj_iff hX hM hf (m := ⟨k.1, hi⟩)).2 hkx) hk⟩
    · exact fun ⟨i, h⟩ => (isScottOpen_extent_scottSystem U).upper (finiteProj_le hX hM hf i x) h

end System

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}}

/-- A finite locale is strongly algebraic. -/
theorem IsLocalic.isStronglyAlgebraic_of_finite [Finite D.Ω] (hD : D.IsLocalic) :
    D.IsStronglyAlgebraic :=
  have := hD.finite_pt
  ⟨hD.isSpectralAlgebraic_of_finite, fun _ _ _ => Set.toFinite _⟩

/-- Exercise 13: a locale is strongly algebraic iff it is a directed bilimit of finite locales. -/
theorem isStronglyAlgebraic_iff_exists_bilimit (hD : D.IsLocalic) :
    D.IsStronglyAlgebraic ↔ ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
      (S : EPSystem.{u, u} ι) (j : ∀ i, Hom (S.obj i) D) (q : ∀ i, Hom D (S.obj i)),
      IsBilimit S j q ∧ ∀ i, (S.obj i).IsLocalic ∧ Finite (S.obj i).Ω := by
  constructor
  · intro h
    let _ := hD.specPartialOrder
    let ι := {M : Set D.pt // IsMubClosed M ∧ M.Finite}
    have hcl (A : Set D.pt) (hA : A.Finite) (hAc : ∀ a ∈ A, IsCompactElement a) :
        ∃ M : ι, A ⊆ M.1 := ⟨⟨mubClosure A, isMubClosed_mubClosure
          h.toIsSpectralAlgebraic.isCoherentAlgebraic hAc, h.finite_mubClosure A hA hAc⟩,
            subset_mubClosure⟩
    have hdir : IsDirectedOrder ι := ⟨fun M N => by
      obtain ⟨K, hK⟩ := hcl (M.1 ∪ N.1) (M.2.2.union N.2.2)
        fun a ha => ha.elim (M.2.1.compact a) (N.2.1.compact a)
      exact ⟨K, Set.subset_union_left.trans hK, Set.subset_union_right.trans hK⟩⟩
    have hne : Nonempty ι := let ⟨M, _⟩ := hcl ∅ Set.finite_empty (by simp); ⟨M⟩
    refine ⟨ι, inferInstance, hdir, hne, _, _, _,
      (isBilimit_finiteSystem h.toIsSpectralAlgebraic.isCoherentAlgebraic (M := fun M : ι => M.1)
        (fun M => M.2.1) (fun M => M.2.2) (fun _ _ h => h) fun k hk => ?_).of_homeo
        h.toIsSpectralAlgebraic.homeoScott, fun M => ?_⟩
    · obtain ⟨M, hM⟩ := hcl {k} (Set.finite_singleton k) (by rintro _ rfl; exact hk)
      exact ⟨M, hM rfl⟩
    · have : Finite M.1 := M.2.2
      exact ⟨isLocalic_scottSystem_of_finite (X := M.1),
        inferInstanceAs (Finite (scottSystem M.1).Ω)⟩
  · rintro ⟨ι, _, _, _, S, j, q, h, hS⟩
    exact h.isStronglyAlgebraic hD fun i =>
      have := (hS i).2
      (hS i).1.isStronglyAlgebraic_of_finite

/-- Exercise 12: a locale is strongly algebraic and second countable (in the book's words strongly
`ω`-algebraic) iff it is the bilimit of a sequence of finite locales, that is, an SFP domain. -/
theorem isStronglyAlgebraic_and_isSecondCountable_iff (hD : D.IsLocalic) :
    D.IsStronglyAlgebraic ∧ D.IsSecondCountable ↔
      ∃ (S : EPSystem.{u, u} ℕ) (j : ∀ i, Hom (S.obj i) D) (q : ∀ i, Hom D (S.obj i)),
      IsBilimit S j q ∧ ∀ i, (S.obj i).IsLocalic ∧ Finite (S.obj i).Ω := by
  constructor
  · rintro ⟨h, hc⟩
    have hc : Countable (Compacts D.pt) := (h.toIsSpectralAlgebraic.isSecondCountable_iff.1 hc).2
    let _ := hD.specPartialOrder
    obtain ⟨e, he⟩ := hc.exists_injective_nat
    let A (n : ℕ) : Set D.pt := Subtype.val '' {k : Compacts D.pt | e k < n}
    have hA (n : ℕ) : (A n).Finite := ((Set.finite_lt_nat n).preimage he.injOn).image _
    have hAc (n : ℕ) : ∀ a ∈ A n, IsCompactElement a := by
      rintro _ ⟨k, _, rfl⟩
      exact k.2
    have hmono : Monotone fun n => mubClosure (A n) := fun m n hmn =>
      mubClosure_mono (Set.image_mono fun k (hk : e k < m) => hk.trans_le hmn)
    refine ⟨_, _, _, (isBilimit_finiteSystem h.toIsSpectralAlgebraic.isCoherentAlgebraic
      (fun n => isMubClosed_mubClosure h.toIsSpectralAlgebraic.isCoherentAlgebraic (hAc n))
      (fun n => h.finite_mubClosure _ (hA n) (hAc n)) hmono fun k hk =>
        ⟨e ⟨k, hk⟩ + 1, subset_mubClosure ⟨⟨k, hk⟩, Nat.lt_succ_self _, rfl⟩⟩).of_homeo
        h.toIsSpectralAlgebraic.homeoScott, fun n => ?_⟩
    have : Finite (mubClosure (A n)) := h.finite_mubClosure _ (hA n) (hAc n)
    exact ⟨isLocalic_scottSystem_of_finite (X := mubClosure (A n)),
      inferInstanceAs (Finite (scottSystem (mubClosure (A n))).Ω)⟩
  · rintro ⟨S, j, q, h, hS⟩
    refine ⟨h.isStronglyAlgebraic hD fun i =>
      have := (hS i).2
      (hS i).1.isStronglyAlgebraic_of_finite, h.isSecondCountable fun i => ?_⟩
    have := (hS i).2
    exact ⟨Set.univ, Set.countable_univ, fun a => ⟨{a}, Set.subset_univ _, sSup_singleton⟩⟩

section Closure

theorem isDirectedOrder_prod {ι : Type u} {κ : Type v} [Preorder ι] [Preorder κ]
    [IsDirectedOrder ι] [IsDirectedOrder κ] : IsDirectedOrder (ι × κ) := ⟨fun p r =>
  let ⟨i, h1, h2⟩ := exists_ge_ge p.1 r.1
  let ⟨k, h3, h4⟩ := exists_ge_ge p.2 r.2
  ⟨(i, k), ⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

variable {E : TopSystem.{u₁, v₁}}

/-- A spectral algebraic locale with finitely many points is strongly algebraic. -/
theorem IsSpectralAlgebraic.isStronglyAlgebraic_of_finite_pt [Finite D.pt]
    (hD : D.IsSpectralAlgebraic) : D.IsStronglyAlgebraic := ⟨hD, fun _ _ _ => Set.toFinite _⟩

/-- Exercise 6, last part: the lifting of a strongly algebraic locale is strongly algebraic. -/
theorem IsStronglyAlgebraic.lift (hD : D.IsStronglyAlgebraic) :
    (TopSystem.lift D).IsStronglyAlgebraic := by
  obtain ⟨ι, _, _, _, S, j, q, h, hS⟩ :=
    (isStronglyAlgebraic_iff_exists_bilimit hD.localic).1 hD
  refine (isBilimit_ofEmbeddings (fun i => (h.isEP i).lift) (fun i k hik => ?_)
    hD.localic.lift ?_).isStronglyAlgebraic hD.localic.lift fun i => ?_
  · change liftMap (q i) ⨾ liftMap (j i) ≤ liftMap (q k) ⨾ liftMap (j k)
    rw [← liftMap_comp, ← liftMap_comp]
    exact liftMap_mono (h.monotone_idem hik)
  · have := h.join.liftMap
    simpa only [liftMap_comp, liftMap_id] using this
  · have := (hS i).2
    have := (hS i).1.finite_pt
    have : Finite (TopSystem.lift (S.obj i)).pt := inferInstanceAs (Finite (Option (S.obj i).pt))
    exact (hS i).1.isSpectralAlgebraic_of_finite.lift.isStronglyAlgebraic_of_finite_pt

/-- Exercise 6, last part: the product of strongly algebraic locales is strongly algebraic. -/
theorem IsStronglyAlgebraic.prod (hD : D.IsStronglyAlgebraic) (hE : E.IsStronglyAlgebraic) :
    (TopSystem.prod D E).IsStronglyAlgebraic := by
  obtain ⟨ι, _, _, _, S, j, q, h, hS⟩ :=
    (isStronglyAlgebraic_iff_exists_bilimit hD.localic).1 hD
  obtain ⟨κ, _, _, _, S', j', q', h', hS'⟩ :=
    (isStronglyAlgebraic_iff_exists_bilimit hE.localic).1 hE
  have : IsDirectedOrder (ι × κ) := isDirectedOrder_prod
  have hm : Monotone fun p : ι × κ => q p.1 ⨾ j p.1 := fun _ _ hp => h.monotone_idem hp.1
  have hm' : Monotone fun p : ι × κ => q' p.2 ⨾ j' p.2 := fun _ _ hp => h'.monotone_idem hp.2
  have hL := hD.localic.prod hE.localic
  refine (isBilimit_ofEmbeddings (ι := ι × κ) (fun p => (h.isEP p.1).prod (h'.isEP p.2))
    (fun p r hpr => ?_) hL ?_).isStronglyAlgebraic hL fun p => ?_
  · change prodMap (q p.1) (q' p.2) ⨾ prodMap (j p.1) (j' p.2) ≤
      prodMap (q r.1) (q' r.2) ⨾ prodMap (j r.1) (j' r.2)
    rw [← prodMap_comp, ← prodMap_comp]
    exact prodMap_mono (hm hpr) (hm' hpr)
  · have H := IsHomJoin.prodMap hm hm'
      (h.join.comp_cofinal h.monotone_idem Prod.fst fun i => ⟨(i, Classical.arbitrary κ), le_rfl⟩)
      (h'.join.comp_cofinal h'.monotone_idem Prod.snd fun k => ⟨(Classical.arbitrary ι, k), le_rfl⟩)
    simpa only [prodMap_comp, prodMap_id] using H
  · have := (hS p.1).2
    have := (hS p.1).1.finite_pt
    have := (hS' p.2).2
    have := (hS' p.2).1.finite_pt
    have : Finite (TopSystem.prod (S.obj p.1) (S'.obj p.2)).pt :=
      inferInstanceAs (Finite ((S.obj p.1).pt × (S'.obj p.2).pt))
    exact ((hS p.1).1.isSpectralAlgebraic_of_finite.prod
      (hS' p.2).1.isSpectralAlgebraic_of_finite).isStronglyAlgebraic_of_finite_pt

/-- Exercise 6, last part: the disjoint sum of strongly algebraic locales is strongly algebraic. -/
theorem IsStronglyAlgebraic.add (hD : D.IsStronglyAlgebraic) (hE : E.IsStronglyAlgebraic) :
    (TopSystem.add D E).IsStronglyAlgebraic := by
  obtain ⟨ι, _, _, _, S, j, q, h, hS⟩ :=
    (isStronglyAlgebraic_iff_exists_bilimit hD.localic).1 hD
  obtain ⟨κ, _, _, _, S', j', q', h', hS'⟩ :=
    (isStronglyAlgebraic_iff_exists_bilimit hE.localic).1 hE
  have : IsDirectedOrder (ι × κ) := isDirectedOrder_prod
  have hm : Monotone fun p : ι × κ => q p.1 ⨾ j p.1 := fun _ _ hp => h.monotone_idem hp.1
  have hm' : Monotone fun p : ι × κ => q' p.2 ⨾ j' p.2 := fun _ _ hp => h'.monotone_idem hp.2
  have hL := hD.localic.add hE.localic
  refine (isBilimit_ofEmbeddings (ι := ι × κ) (fun p => (h.isEP p.1).add (h'.isEP p.2))
    (fun p r hpr => ?_) hL ?_).isStronglyAlgebraic hL fun p => ?_
  · change addMap (q p.1) (q' p.2) ⨾ addMap (j p.1) (j' p.2) ≤
      addMap (q r.1) (q' r.2) ⨾ addMap (j r.1) (j' r.2)
    rw [← addMap_comp, ← addMap_comp]
    exact addMap_mono (hm hpr) (hm' hpr)
  · have H := IsHomJoin.addMap
      (h.join.comp_cofinal h.monotone_idem Prod.fst fun i => ⟨(i, Classical.arbitrary κ), le_rfl⟩)
      (h'.join.comp_cofinal h'.monotone_idem Prod.snd fun k => ⟨(Classical.arbitrary ι, k), le_rfl⟩)
    simpa only [addMap_comp, addMap_id] using H
  · have := (hS p.1).2
    have := (hS p.1).1.finite_pt
    have := (hS' p.2).2
    have := (hS' p.2).1.finite_pt
    have : Finite (TopSystem.add (S.obj p.1) (S'.obj p.2)).pt :=
      inferInstanceAs (Finite ((S.obj p.1).pt ⊕ (S'.obj p.2).pt))
    exact ((hS p.1).1.isSpectralAlgebraic_of_finite.add
      (hS' p.2).1.isSpectralAlgebraic_of_finite).isStronglyAlgebraic_of_finite_pt

/-- Exercise 6, last part: the separated sum of strongly algebraic locales is strongly
algebraic. -/
theorem IsStronglyAlgebraic.sepSum (hD : D.IsStronglyAlgebraic) (hE : E.IsStronglyAlgebraic) :
    (TopSystem.sepSum D E).IsStronglyAlgebraic := (hD.add hE).lift

section Coalesced

variable {x₀ : D.pt} {y₀ : E.pt} (hx₀ : D.IsBottom x₀) (hy₀ : E.IsBottom y₀)

/-- The components of a compact point of the coalesced sum are compact. -/
theorem isCompactElement_of_coal {p : (coal hx₀ hy₀).pt} (hp : IsCompactElement p) :
    IsCompactElement p.1.1 ∧ IsCompactElement p.1.2 := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  constructor
  · rintro T u ⟨t, ht⟩ hd hu hxu
    rcases h with h | h
    · exact ⟨t, ht, h.spec t⟩
    · let i (t : D.pt) : (coal hx₀ hy₀).pt := ⟨(t, y), .inr h⟩
      have hi : Monotone i := fun _ _ h => (spec_coal_iff hx₀ hy₀).2 ⟨h, .refl y⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := hp (i '' T) (i u) ⟨_, t, ht, rfl⟩ (hd.image_of_monotone hi)
        ⟨by rintro _ ⟨s, hs, rfl⟩; exact hi (hu.1 hs), fun z hz => (spec_coal_iff hx₀ hy₀).2
          ⟨hu.2 fun s hs => ((spec_coal_iff hx₀ hy₀).1 (hz ⟨s, hs, rfl⟩)).1, h.spec _⟩⟩ (hi hxu)
      exact ⟨s, hs, ((spec_coal_iff hx₀ hy₀).1 hxs).1⟩
  · rintro T u ⟨t, ht⟩ hd hu hyu
    rcases h with h | h
    · let i (t : E.pt) : (coal hx₀ hy₀).pt := ⟨(x, t), .inl h⟩
      have hi : Monotone i := fun _ _ h => (spec_coal_iff hx₀ hy₀).2 ⟨.refl x, h⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := hp (i '' T) (i u) ⟨_, t, ht, rfl⟩ (hd.image_of_monotone hi)
        ⟨by rintro _ ⟨s, hs, rfl⟩; exact hi (hu.1 hs), fun z hz => (spec_coal_iff hx₀ hy₀).2
          ⟨h.spec _, hu.2 fun s hs => ((spec_coal_iff hx₀ hy₀).1 (hz ⟨s, hs, rfl⟩)).2⟩⟩ (hi hyu)
      exact ⟨s, hs, ((spec_coal_iff hx₀ hy₀).1 hys).2⟩
    · exact ⟨t, ht, h.spec t⟩

/-- The components of a minimal upper bound in the coalesced sum are minimal upper bounds. -/
theorem isMub_of_coal {T : Set (coal hx₀ hy₀).pt} {p : (coal hx₀ hy₀).pt} (hp : IsMub T p) :
    IsMub ((fun t => t.1.1) '' T) p.1.1 ∧ IsMub ((fun t => t.1.2) '' T) p.1.2 := by
  have hub (t) (ht : t ∈ T) := (spec_coal_iff hx₀ hy₀).1 (hp.1 ht)
  constructor
  · refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact (hub t ht).1, fun x hx hxp => ?_⟩
    have h : D.IsBottom x ∨ E.IsBottom p.1.2 := p.2.imp_left fun h a =>
      ⟨fun ha => (h a).1 (hxp a ha), fun ha => ha ▸ sat_top⟩
    exact ((spec_coal_iff hx₀ hy₀).1 (hp.2 (y := ⟨(x, p.1.2), h⟩)
      (fun t ht => (spec_coal_iff hx₀ hy₀).2 ⟨hx ⟨t, ht, rfl⟩, (hub t ht).2⟩)
      ((spec_coal_iff hx₀ hy₀).2 ⟨hxp, .refl _⟩))).1
  · refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact (hub t ht).2, fun y hy hyp => ?_⟩
    have h : D.IsBottom p.1.1 ∨ E.IsBottom y := p.2.imp_right fun h a =>
      ⟨fun ha => (h a).1 (hyp a ha), fun ha => ha ▸ sat_top⟩
    exact ((spec_coal_iff hx₀ hy₀).1 (hp.2 (y := ⟨(p.1.1, y), h⟩)
      (fun t ht => (spec_coal_iff hx₀ hy₀).2 ⟨(hub t ht).1, hy ⟨t, ht, rfl⟩⟩)
      ((spec_coal_iff hx₀ hy₀).2 ⟨.refl _, hyp⟩))).2

/-- Exercise 6, last part: the coalesced sum of strongly algebraic locales is strongly algebraic.
Here we argue with MUB-closures: that of a finite set `S` of compact points is contained in the
product of the MUB-closures of the two projections of `S`. -/
theorem IsStronglyAlgebraic.coal (hD : D.IsStronglyAlgebraic) (hE : E.IsStronglyAlgebraic) :
    (TopSystem.coal hx₀ hy₀).IsStronglyAlgebraic := by
  have hL := hD.toIsSpectralAlgebraic.coal hx₀ hy₀ hE.toIsSpectralAlgebraic
  refine ⟨hL, fun S hf hS => ?_⟩
  let _ := hD.localic.specPartialOrder
  let _ := hE.localic.specPartialOrder
  let _ := hL.localic.specPartialOrder
  have hA : ∀ x ∈ (fun s : (TopSystem.coal hx₀ hy₀).pt => s.1.1) '' S, IsCompactElement x := by
    rintro _ ⟨s, hs, rfl⟩
    exact (isCompactElement_of_coal hx₀ hy₀ (hS s hs)).1
  have hB : ∀ y ∈ (fun s : (TopSystem.coal hx₀ hy₀).pt => s.1.2) '' S, IsCompactElement y := by
    rintro _ ⟨s, hs, rfl⟩
    exact (isCompactElement_of_coal hx₀ hy₀ (hS s hs)).2
  have hfin := (hD.finite_mubClosure _ (hf.image _) hA).prod
    (hE.finite_mubClosure _ (hf.image _) hB)
  refine (hfin.preimage Subtype.val_injective.injOn).subset (mubClosure_subset ?_ ?_)
  · exact fun s hs => ⟨subset_mubClosure ⟨s, hs, rfl⟩, subset_mubClosure ⟨s, hs, rfl⟩⟩
  · intro T hT hTf p hp
    have h := isMub_of_coal hx₀ hy₀ hp
    exact ⟨(isMubClosed_mubClosure hD.isCoherentAlgebraic hA).mub _
        (by rintro _ ⟨t, ht, rfl⟩; exact (hT ht).1) (hTf.image _) _ h.1,
      (isMubClosed_mubClosure hE.isCoherentAlgebraic hB).mub _
        (by rintro _ ⟨t, ht, rfl⟩; exact (hT ht).2) (hTf.image _) _ h.2⟩

end Coalesced

end Closure

end TopSystem

end TopologyViaLogic
