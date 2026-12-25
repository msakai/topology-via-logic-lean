module

public import TopologyViaLogic.Chapter10.FunctionSpaces

/-!
# Section 10.6, first part: MUB-closed sets of compact points

This part of the section is about an algebraic dcpo `X` whose compact elements satisfy the 2/3 SFP
condition of Lemma 9.3.6 (such `X` are the dcpos of points of spectral algebraic locales). The main
result is Proposition 10.6.3, a special case of Smyth's theorem: if the dcpo of Scott continuous
maps `X → X` is algebraic, then every finite set of compact elements has a finite MUB-closure.
-/

@[expose] public section

open Order

universe u v w

namespace TopologyViaLogic

section Directed

variable {X : Type u} [Preorder X]

/-- In a directed set, finitely many upward closed conditions can be satisfied simultaneously. -/
theorem _root_.DirectedOn.exists_forall_finset {ι : Type w} {S : Set X} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) (F : Finset ι) {P : ι → X → Prop}
    (hP : ∀ i x y, x ≤ y → P i x → P i y) (h : ∀ i ∈ F, ∃ s ∈ S, P i s) :
    ∃ s ∈ S, ∀ i ∈ F, P i s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_, hne.some_mem, by simp⟩
  | insert i F _ ih =>
    obtain ⟨s, hs, h1⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨t, ht, h2⟩ := h i (Finset.mem_insert_self i F)
    obtain ⟨r, hr, hsr, htr⟩ := hd s hs t ht
    exact ⟨r, hr, (Finset.forall_mem_insert _ _ _).2
      ⟨hP i t r htr h2, fun j hj => hP j s r hsr (h1 j hj)⟩⟩

/-- A finite non-empty directed set has a greatest element. -/
theorem _root_.DirectedOn.exists_isGreatest_of_finite {S : Set X} (hne : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) (hS : S.Finite) : ∃ x, IsGreatest S x := by
  obtain ⟨x, hx, h⟩ := hd.exists_forall_finset hne hS.toFinset (P := fun i x => i ≤ x)
    (fun _ _ _ h h' => h'.trans h) fun i hi => ⟨i, hS.mem_toFinset.1 hi, le_rfl⟩
  exact ⟨x, hx, fun y hy => h y (hS.mem_toFinset.2 hy)⟩

end Directed

section Mub

variable {X : Type u} [Preorder X]

/-- `x` is a minimal upper bound of `T`. -/
def IsMub (T : Set X) (x : X) : Prop := Minimal (· ∈ upperBounds T) x

/-- Definition 10.6.1: a set of compact elements is MUB-closed if it contains all minimal upper
bounds of its finite subsets. -/
structure IsMubClosed (M : Set X) : Prop where
  compact : ∀ m ∈ M, IsCompactElement m
  mub : ∀ T ⊆ M, T.Finite → ∀ x, IsMub T x → x ∈ M

/-- The stages `Sₙ` of the construction of the MUB-closure. -/
def mubStage (S : Set X) : ℕ → Set X
  | 0 => S
  | n + 1 => {x | ∃ T ⊆ mubStage S n, T.Finite ∧ IsMub T x}

/-- The MUB-closure of a set of compact elements. -/
def mubClosure (S : Set X) : Set X := ⋃ n, mubStage S n

end Mub

section PartialOrder

variable {X : Type u} [PartialOrder X] {S : Set X}

theorem isMub_singleton (x : X) : IsMub {x} x :=
  ⟨by simp, fun y hy _ => hy rfl⟩

theorem mubStage_subset_succ (n : ℕ) : mubStage S n ⊆ mubStage S (n + 1) := fun x hx =>
  ⟨{x}, Set.singleton_subset_iff.2 hx, Set.finite_singleton x, isMub_singleton x⟩

theorem mubStage_mono : Monotone (mubStage S) := monotone_nat_of_le_succ mubStage_subset_succ

theorem subset_mubClosure : S ⊆ mubClosure S := Set.subset_iUnion (mubStage S) 0

/-- A finite subset of the closure is contained in a stage. -/
theorem exists_stage {T : Set X} (hT : T.Finite) (h : T ⊆ mubClosure S) :
    ∃ n, T ⊆ mubStage S n := by
  have hd : DirectedOn (· ≤ ·) (Set.univ : Set ℕ) := fun m _ n _ =>
    ⟨max m n, trivial, le_max_left m n, le_max_right m n⟩
  obtain ⟨n, _, hn⟩ := hd.exists_forall_finset ⟨0, trivial⟩ hT.toFinset
    (P := fun x n => x ∈ mubStage S n)
    (fun _ _ _ h hx => mubStage_mono h hx) fun x hx =>
      let ⟨n, hn⟩ := Set.mem_iUnion.1 (h (hT.mem_toFinset.1 hx)); ⟨n, trivial, hn⟩
  exact ⟨n, fun x hx => hn x (hT.mem_toFinset.2 hx)⟩

/-- The MUB-closure is contained in every set with the closure property, compact or not. -/
theorem mubClosure_subset {M : Set X} (hS : S ⊆ M)
    (hM : ∀ T ⊆ M, T.Finite → ∀ x, IsMub T x → x ∈ M) : mubClosure S ⊆ M := by
  refine Set.iUnion_subset fun n => ?_
  induction n with
  | zero => exact hS
  | succ n ih =>
    rintro x ⟨T, hT, hf, hx⟩
    exact hM T (hT.trans ih) hf x hx

theorem mubClosure_mono {S' : Set X} (h : S ⊆ S') : mubClosure S ⊆ mubClosure S' :=
  mubClosure_subset (h.trans subset_mubClosure) fun _ hT hf _ hx =>
    let ⟨n, hn⟩ := exists_stage hf hT
    Set.mem_iUnion.2 ⟨n + 1, _, hn, hf, hx⟩

end PartialOrder

/-- The basic setting of Section 10.6: an algebraic dcpo with the 2/3 SFP property. -/
structure IsCoherentAlgebraic (X : Type u) [Preorder X] : Prop extends IsAlgebraicDcpo X where
  twoThirds : TwoThirdsSFP (Compacts X)

section Setting

variable {X : Type u} [PartialOrder X] (hX : IsCoherentAlgebraic X)

include hX

/-- Minimal upper bounds of finite sets of compact elements are compact. -/
theorem IsMub.isCompactElement {T : Set X} (hT : T.Finite) (hc : ∀ t ∈ T, IsCompactElement t)
    {x : X} (hx : IsMub T x) : IsCompactElement x := by
  obtain ⟨k, hk, h⟩ := (hX.directed x).exists_forall_finset (hX.nonempty x) hT.toFinset
    (P := fun t k => t ≤ k) (fun _ _ _ h h' => h'.trans h) fun t ht => by
      have ht := hT.mem_toFinset.1 ht
      exact ⟨t, ⟨hc t ht, hx.1 ht⟩, le_rfl⟩
  have := hx.2 (fun t ht => h t (hT.mem_toFinset.2 ht)) hk.2
  exact this.antisymm hk.2 ▸ hk.1

/-- The 2/3 SFP property: a finite set of compact elements has finitely many minimal upper bounds,
and every upper bound is above one of them. -/
theorem finite_mub {T : Set X} (hT : T.Finite) (hc : ∀ t ∈ T, IsCompactElement t) :
    {x | IsMub T x}.Finite ∧ ∀ u ∈ upperBounds T, ∃ x ≤ u, IsMub T x := by
  classical
  let F : Finset (Compacts X) := hT.toFinset.attach.image fun t : hT.toFinset =>
    (⟨t.1, hc t.1 (hT.mem_toFinset.1 t.2)⟩ : Compacts X)
  obtain ⟨M, h1, h2⟩ := hX.twoThirds F
  have h1 (m) (hm : m ∈ M) : m.1 ∈ upperBounds T := fun t ht =>
    h1 m hm ⟨t, hc t ht⟩ (Finset.mem_image.2 ⟨⟨t, hT.mem_toFinset.2 ht⟩, by simp, rfl⟩)
  have h2 (u : X) (hu : u ∈ upperBounds T) : ∃ m ∈ M, m.1 ≤ u := by
    obtain ⟨k, hk, h⟩ := (hX.directed u).exists_forall_finset (hX.nonempty u) hT.toFinset
      (P := fun t k => t ≤ k) (fun _ _ _ h h' => h'.trans h) fun t ht => by
        have ht := hT.mem_toFinset.1 ht
        exact ⟨t, ⟨hc t ht, hu ht⟩, le_rfl⟩
    obtain ⟨m, hm, hmk⟩ := h2 ⟨k, hk.1⟩ fun s hs => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hs
      exact h t.1 t.2
    exact ⟨m, hm, le_trans hmk hk.2⟩
  constructor
  · refine (M.image Subtype.val).finite_toSet.subset fun x hx => ?_
    obtain ⟨m, hm, hmx⟩ := h2 x hx.1
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, hm, hmx.antisymm (hx.2 (h1 m hm) hmx)⟩)
  · intro u hu
    obtain ⟨m₀, hm₀, hmu⟩ := h2 u hu
    obtain ⟨m, hmm₀, hm⟩ := (M.finite_toSet.exists_le_minimal (Finset.mem_coe.2 hm₀))
    refine ⟨m.1, le_trans hmm₀ hmu, h1 m hm.1, fun v hv hvm => ?_⟩
    obtain ⟨m', hm', h'⟩ := h2 v hv
    exact le_trans (hm.2 hm' (show m'.1 ≤ m.1 from le_trans h' hvm)) h'

/-- The MUB-closure is MUB-closed. -/
theorem isMubClosed_mubClosure {S : Set X} (hS : ∀ s ∈ S, IsCompactElement s) :
    IsMubClosed (mubClosure S) where
  compact := by
    have : ∀ n, ∀ x ∈ mubStage S n, IsCompactElement x := fun n => by
      induction n with
      | zero => exact hS
      | succ n ih =>
        rintro x ⟨T, hT, hf, hx⟩
        exact hx.isCompactElement hX hf fun t ht => ih t (hT ht)
    intro m hm
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hm
    exact this n m hn
  mub T hT hf x hx :=
    let ⟨n, hn⟩ := exists_stage hf hT
    Set.mem_iUnion.2 ⟨n + 1, T, hn, hf, hx⟩

/-- The MUB-closure is the least MUB-closed set containing the given one. -/
theorem isLeast_mubClosure {S : Set X} (hS : ∀ s ∈ S, IsCompactElement s) :
    IsLeast {M | IsMubClosed M ∧ S ⊆ M} (mubClosure S) :=
  ⟨⟨isMubClosed_mubClosure hX hS, subset_mubClosure⟩, fun _ hM => mubClosure_subset hM.2 hM.1.mub⟩

theorem finite_mubStage {S : Set X} (hf : S.Finite) (hS : ∀ s ∈ S, IsCompactElement s) (n : ℕ) :
    (mubStage S n).Finite := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have : mubStage S (n + 1) = ⋃ T ∈ 𝒫 mubStage S n, {x | T.Finite ∧ IsMub T x} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_powerset_iff]
      exact ⟨fun ⟨T, h1, h2⟩ => ⟨T, h1, h2⟩, fun ⟨T, h1, h2⟩ => ⟨T, h1, h2⟩⟩
    rw [this]
    refine ih.powerset.biUnion fun T hT => ?_
    refine (finite_mub hX (ih.subset hT) fun t ht => ?_).1.subset fun x hx => hx.2
    exact (isMubClosed_mubClosure hX hS).compact t (Set.mem_iUnion.2 ⟨n, hT ht⟩)

section Retraction

variable {M : Set X} (hM : IsMubClosed M)

include hM

theorem IsMubClosed.nonempty_below (x : X) : {m ∈ M | m ≤ x}.Nonempty := by
  obtain ⟨m, hmx, hm⟩ := (finite_mub hX Set.finite_empty (by simp)).2 x (by simp)
  exact ⟨m, hM.mub ∅ (Set.empty_subset _) Set.finite_empty m hm, hmx⟩

theorem IsMubClosed.directedOn_below (x : X) : DirectedOn (· ≤ ·) {m ∈ M | m ≤ x} := by
  rintro m ⟨hm, hmx⟩ n ⟨hn, hnx⟩
  have hsub : ({m, n} : Set X) ⊆ M := by
    rintro _ (rfl | rfl)
    exacts [hm, hn]
  have hfin : ({m, n} : Set X).Finite := Set.toFinite _
  obtain ⟨k, hkx, hk⟩ := (finite_mub hX hfin fun t ht => hM.compact t (hsub ht)).2 x (by
    rintro _ (rfl | rfl)
    exacts [hmx, hnx])
  exact ⟨k, ⟨hM.mub _ hsub hfin k hk, hkx⟩, hk.1 (.inl rfl), hk.1 (.inr rfl)⟩

/-- Lemma 10.6.2: the function `e` with `e(x) = ⨆ {m ∈ M : m ≤ x}`. -/
noncomputable def mubMap : ScottMap X X :=
  ⟨fun x => (hX.dcpo _ (hM.nonempty_below hX x) (hM.directedOn_below hX x)).choose, by
    have h (x : X) := (hX.dcpo _ (hM.nonempty_below hX x) (hM.directedOn_below hX x)).choose_spec
    refine fun S hne hd x hx => ⟨?_, fun y hy => (h x).2 ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact (h s).2 fun m hm => (h x).1 ⟨hm.1, hm.2.trans (hx.1 hs)⟩
    · rintro m ⟨hm, hmx⟩
      obtain ⟨s, hs, hms⟩ := hM.compact m hm S x hne hd hx hmx
      exact ((h s).1 ⟨hm, hms⟩).trans (hy ⟨s, hs, rfl⟩)⟩

theorem isLUB_mubMap (x : X) : IsLUB {m ∈ M | m ≤ x} ((mubMap hX hM).1 x) :=
  (hX.dcpo _ (hM.nonempty_below hX x) (hM.directedOn_below hX x)).choose_spec

/-- Lemma 10.6.2 (i): `e` is below the identity. -/
theorem mubMap_le (x : X) : (mubMap hX hM).1 x ≤ x := (isLUB_mubMap hX hM x).2 fun _ h => h.2

/-- Lemma 10.6.2 (i): `e` fixes the elements of `M`. -/
theorem mubMap_of_mem {m : X} (hm : m ∈ M) : (mubMap hX hM).1 m = m :=
  (mubMap_le hX hM m).antisymm ((isLUB_mubMap hX hM m).1 ⟨hm, le_rfl⟩)

/-- Lemma 10.6.2 (ii): the compact fixpoints of `e` are the elements of `M`. -/
theorem mubMap_eq_self_iff {x : X} (hx : IsCompactElement x) :
    (mubMap hX hM).1 x = x ↔ x ∈ M := by
  refine ⟨fun h => ?_, mubMap_of_mem hX hM⟩
  obtain ⟨m, hm, hxm⟩ := hx _ _ (hM.nonempty_below hX x) (hM.directedOn_below hX x)
    (isLUB_mubMap hX hM x) h.ge
  exact hxm.antisymm hm.2 ▸ hm.1

/-- Lemma 10.6.2 (iii): `e` is idempotent. -/
theorem mubMap_mubMap (x : X) : (mubMap hX hM).1 ((mubMap hX hM).1 x) = (mubMap hX hM).1 x :=
  (mubMap_le hX hM _).antisymm ((isLUB_mubMap hX hM x).2 fun _ hm =>
    (mubMap_of_mem hX hM hm.1).ge.trans ((mubMap hX hM).2.monotone
      ((isLUB_mubMap hX hM x).1 hm)))

omit hX hM in
/-- The fixpoints of a function below the identity are closed under minimal upper bounds. -/
theorem fix_mub {g : ScottMap X X} {D : Set X} (hg : ∀ x ∈ D, g.1 x ≤ x) (hD : IsLowerSet D)
    {T : Set X} (hT : ∀ t ∈ T, t ∈ D → g.1 t = t) {x : X} (hx : IsMub T x) (hxD : x ∈ D) :
    g.1 x = x :=
  (hg x hxD).antisymm (hx.2 (fun t ht =>
    (hT t ht (hD (hx.1 ht) hxD)).ge.trans (g.2.monotone (hx.1 ht))) (hg x hxD))

/-- Lemma 10.6.2 (vi): `e` is monotone in `M`, and reflects inclusion. -/
theorem mubMap_le_mubMap_iff {M' : Set X} (hM' : IsMubClosed M') :
    mubMap hX hM ≤ mubMap hX hM' ↔ M ⊆ M' := by
  constructor
  · intro h m hm
    refine (mubMap_eq_self_iff hX hM' (hM.compact m hm)).1 ((mubMap_le hX hM' m).antisymm ?_)
    exact (mubMap_of_mem hX hM hm).ge.trans (ScottMap.monotone_apply m h)
  · exact fun h x => (isLUB_mubMap hX hM x).2 fun m hm => (isLUB_mubMap hX hM' x).1 ⟨h hm.1, hm.2⟩

/-- If `M` is finite then `e(x)` is the greatest element of `M` below `x`. -/
theorem isGreatest_mubMap (hf : M.Finite) (x : X) :
    IsGreatest {m ∈ M | m ≤ x} ((mubMap hX hM).1 x) := by
  obtain ⟨m, hm⟩ := (hM.directedOn_below hX x).exists_isGreatest_of_finite
    (hM.nonempty_below hX x) (hf.subset fun _ h => h.1)
  exact (isLUB_mubMap hX hM x).unique hm.isLUB ▸ hm

/-- Lemma 10.6.2 (iv): if `M` is finite then `e` is a compact element of the function space. -/
theorem isCompactElement_mubMap (hf : M.Finite) : IsCompactElement (mubMap hX hM) := by
  intro G g hne hd hg hle
  have hg := (ScottMap.isLUB_iff hX.dcpo hne hd).1 hg
  obtain ⟨h, hh, H⟩ := hd.exists_forall_finset hne hf.toFinset (P := fun m f => m ≤ f.1 m)
    (fun m _ _ h h' => h'.trans (ScottMap.monotone_apply m h)) fun m hm => by
      have hm := hf.mem_toFinset.1 hm
      obtain ⟨_, ⟨f, hf, rfl⟩, hmf⟩ := hM.compact m hm _ _ (hne.image _)
        (hd.image_of_monotone (ScottMap.monotone_apply m)) (hg m)
        ((mubMap_of_mem hX hM hm).ge.trans (ScottMap.monotone_apply m hle))
      exact ⟨f, hf, hmf⟩
  refine ⟨h, hh, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := (isGreatest_mubMap hX hM hf x).1
  exact (H _ (hf.mem_toFinset.2 h1)).trans (h.2.monotone h2)

end Retraction

/-- Lemma 10.6.2 (i): `e` is the least function below the identity that fixes `S`. -/
theorem mubMap_le_of_fix {S : Set X} (hS : ∀ s ∈ S, IsCompactElement s) {g : ScottMap X X}
    (hg : ∀ x, g.1 x ≤ x) (h : ∀ s ∈ S, g.1 s = s) :
    mubMap hX (isMubClosed_mubClosure hX hS) ≤ g := by
  have : mubClosure S ⊆ {x | g.1 x = x} := mubClosure_subset h fun T hT _ x hx =>
    fix_mub (D := Set.univ) (fun x _ => hg x) isLowerSet_univ (fun t ht _ => hT ht) hx trivial
  refine fun x => (isLUB_mubMap hX _ x).2 fun m hm => ?_
  exact (this hm.1).ge.trans (g.2.monotone hm.2)

section Smyth

variable (hF : IsAlgebraicDcpo (ScottMap X X)) {S : Set X} (hSf : S.Finite)
  (hS : ∀ s ∈ S, IsCompactElement s)

include hF hSf hS

omit hX hS in
/-- If `g` fixes finitely many compact elements, so does some compact approximant of `g`. -/
theorem exists_compact_fix (hX : IsDcpo X) {g : ScottMap X X}
    (hg : ∀ s ∈ S, IsCompactElement s ∧ g.1 s = s) :
    ∃ f, IsCompactElement f ∧ f ≤ g ∧ ∀ s ∈ S, f.1 s = s := by
  obtain ⟨f, hf, h⟩ := (hF.directed g).exists_forall_finset (hF.nonempty g) hSf.toFinset
    (P := fun s f => s ≤ f.1 s) (fun s _ _ h h' => h'.trans (ScottMap.monotone_apply s h))
    fun s hs => by
      have hs := hg s (hSf.mem_toFinset.1 hs)
      obtain ⟨_, ⟨f, hf, rfl⟩, hsf⟩ := hs.1 _ _ ((hF.nonempty g).image _)
        ((hF.directed g).image_of_monotone (ScottMap.monotone_apply s))
        ((ScottMap.isLUB_iff hX (hF.nonempty g) (hF.directed g)).1 (hF.isLUB g) s) hs.2.ge
      exact ⟨f, hf, hsf⟩
  exact ⟨f, hf.1, hf.2, fun s hs => ((ScottMap.monotone_apply s hf.2).trans (hg s hs).2.le).antisymm
    (h s (hSf.mem_toFinset.2 hs))⟩

/-- Lemma 10.6.2 (v): if `S` is finite and the function space is algebraic, then `e` is compact. -/
theorem isCompactElement_mubMap_of_algebraic :
    IsCompactElement (mubMap hX (isMubClosed_mubClosure hX hS)) := by
  obtain ⟨f, hf, hle, h⟩ := exists_compact_fix hF hSf hX.dcpo
    (g := mubMap hX (isMubClosed_mubClosure hX hS)) fun s hs =>
      ⟨hS s hs, mubMap_of_mem hX _ (subset_mubClosure hs)⟩
  have := mubMap_le_of_fix hX hS (fun x => (ScottMap.monotone_apply x hle).trans
    (mubMap_le hX _ x)) h
  exact this.antisymm hle ▸ hf

/-- Lemma 10.6.3.1: any directed subset of the MUB-closure of `S` contains its join. -/
theorem mem_of_isLUB_of_algebraic {Y : Set X} (hY : Y ⊆ mubClosure S) (hne : Y.Nonempty)
    (hd : DirectedOn (· ≤ ·) Y) {m : X} (hm : IsLUB Y m) : m ∈ Y := by
  classical
  have hM := isMubClosed_mubClosure hX hS
  let e := mubMap hX hM
  have hem : e.1 m = m := (mubMap_le hX hM m).antisymm (hm.2 fun y hy =>
    (mubMap_of_mem hX hM (hY hy)).ge.trans (e.2.monotone (hm.1 hy)))
  let g₀ : X → X := fun x => if x ≤ m then e.1 x else m
  have h1 {x : X} (h : x ≤ m) : g₀ x = e.1 x := ite_eq_left h
  have h2 {x : X} (h : ¬ x ≤ m) : g₀ x = m := ite_eq_right h
  have h3 (x : X) : g₀ x ≤ m := by
    by_cases h : x ≤ m
    · exact (h1 h).trans_le ((mubMap_le hX hM x).trans h)
    · exact (h2 h).le
  have hg₀ : UpperScottContinuous g₀ := by
    intro T hTne hTd x hx
    by_cases h : x ≤ m
    · have : g₀ '' T = e.1 '' T := Set.image_congr fun t ht => h1 ((hx.1 ht).trans h)
      rw [this, h1 h]
      exact e.2 hTne hTd hx
    · obtain ⟨t, ht, htm⟩ : ∃ t ∈ T, ¬ t ≤ m := by
        by_contra! h'
        exact h (hx.2 h')
      rw [h2 h]
      refine ⟨?_, fun z hz => (h2 htm).ge.trans (hz ⟨t, ht, rfl⟩)⟩
      rintro _ ⟨s, _, rfl⟩
      exact h3 s
  obtain ⟨f, hf, hfg, hfS⟩ := exists_compact_fix hF (S := S ∩ Set.Iic m) (hSf.inter_of_left _)
    hX.dcpo (g := ⟨g₀, hg₀⟩) fun s hs =>
      ⟨hS s hs.1, (h1 hs.2).trans (mubMap_of_mem hX hM (subset_mubClosure hs.1))⟩
  have hfg (x : X) : f.1 x ≤ g₀ x := ScottMap.monotone_apply x hfg
  have hfix : mubClosure S ⊆ {x | x ∈ Set.Iic m → f.1 x = x} :=
    mubClosure_subset (fun s hs hsm => hfS s ⟨hs, hsm⟩) fun T hT _ x hx hxm =>
      fix_mub (fun y hy => (hfg y).trans ((h1 hy).trans_le (mubMap_le hX hM y)))
        (.Iic m) hT hx hxm
  have hK : IsLUB (ScottMap.const '' Y : Set (ScottMap X X)) (ScottMap.const m) :=
    ScottMap.isLUB_of_pointwise fun x => by
      rw [Set.image_image]
      change IsLUB ((fun y => y) '' Y) m
      rwa [Set.image_id']
  obtain ⟨_, ⟨y, hy, rfl⟩, hfy⟩ := hf _ _ (hne.image _)
    (DirectedOn.image_of_monotone (f := fun y : X => (ScottMap.const y : ScottMap X X))
      (fun _ _ h _ => h) hd) hK fun x => (hfg x).trans (h3 x)
  have hmy : m ≤ y := hm.2 fun z hz => (hfix (hY hz) (hm.1 hz)).ge.trans
    ((f.2.monotone (hm.1 hz)).trans (ScottMap.monotone_apply m hfy))
  exact hmy.antisymm (hm.1 hy) ▸ hy

/-- Proposition 10.6.3, a special case of Smyth's theorem: if the function space `X → X` is
algebraic, then the MUB-closure of a finite set of compact elements is finite. The book's appeal to
König's lemma is replaced by an induction along the ascending chain condition provided by
Lemma 10.6.3.1. -/
theorem finite_mubClosure_of_algebraic : (mubClosure S).Finite := by
  have hwf : WellFoundedGT (mubClosure S) := by
    refine wellFoundedGT_iff_monotone_chain_condition'.2 fun a => ?_
    let Y : Set X := Set.range fun n => (a n).1
    have hYne : Y.Nonempty := ⟨_, 0, rfl⟩
    have hYd : DirectedOn (· ≤ ·) Y := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨_, ⟨max m n, rfl⟩, a.monotone (le_max_left m n), a.monotone (le_max_right m n)⟩
    obtain ⟨m, hm⟩ := hX.dcpo Y hYne hYd
    obtain ⟨n, hn⟩ := mem_of_isLUB_of_algebraic hX hF hSf hS (by
      rintro _ ⟨n, rfl⟩
      exact (a n).2) hYne hYd hm
    have hn : (a n).1 = m := hn
    refine ⟨n, fun k _ hk => (lt_of_lt_of_le hk ?_).false⟩
    change (a k).1 ≤ (a n).1
    exact hn ▸ hm.1 ⟨k, rfl⟩
  let child (y z : X) : Prop := ∃ n, y ∈ mubStage S (n + 1) ∧ y ∉ mubStage S n ∧
    z ∈ mubStage S (n + 2) ∧ y < z
  have hfin (y : X) : {z | child y z}.Finite := by
    by_cases h : ∃ n, y ∈ mubStage S (n + 1) ∧ y ∉ mubStage S n
    · obtain ⟨n, hn, hn'⟩ := h
      refine (finite_mubStage hX hSf hS (n + 2)).subset ?_
      rintro z ⟨k, hk, hk', hz, _⟩
      have h1 : k ≤ n := by
        by_contra! h
        exact hk' (mubStage_mono h hn)
      exact mubStage_mono (by omega) hz
    · refine Set.finite_empty.subset ?_
      rintro z ⟨k, hk, hk', _⟩
      exact h ⟨k, hk, hk'⟩
  have hdesc (y : mubClosure S) : {z | Relation.ReflTransGen child y.1 z}.Finite := by
    induction y using hwf.induction with
    | _ y ih =>
      refine ((Set.finite_singleton y.1).union ((hfin y.1).biUnion
        (t := fun c => {z | child y.1 c ∧ Relation.ReflTransGen child c z})
        fun c hc => ?_)).subset ?_
      · obtain ⟨n, _, _, h3, h4⟩ := id hc
        exact (ih ⟨c, Set.mem_iUnion.2 ⟨n + 2, h3⟩⟩ h4).subset fun z hz => hz.2
      · intro z hz
        rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨c, hc, h⟩
        · exact .inl rfl
        · exact .inr (Set.mem_iUnion₂.2 ⟨c, hc, hc, h⟩)
  have h1 := finite_mubStage hX hSf hS 1
  refine (h1.biUnion (t := fun y => {z | y ∈ mubStage S 1 ∧ Relation.ReflTransGen child y z})
    fun y hy => (hdesc ⟨y, Set.mem_iUnion.2 ⟨1, hy⟩⟩).subset fun z hz => hz.2).subset ?_
  have key : ∀ n, ∀ z ∈ mubStage S (n + 1), ∃ y ∈ mubStage S 1,
      Relation.ReflTransGen child y z := by
    intro n
    induction n with
    | zero => exact fun z hz => ⟨z, hz, .refl⟩
    | succ n ih =>
      intro z hz
      by_cases hz' : z ∈ mubStage S (n + 1)
      · exact ih z hz'
      obtain ⟨T, hT, hTf, hzT⟩ := id hz
      obtain ⟨t, ht, htn⟩ : ∃ t ∈ T, t ∉ mubStage S n := by
        by_contra! h
        exact hz' ⟨T, h, hTf, hzT⟩
      obtain ⟨y, hy, hyt⟩ := ih t (hT ht)
      refine ⟨y, hy, hyt.tail ⟨n, hT ht, htn, hz, lt_of_le_of_ne (hzT.1 ht) ?_⟩⟩
      rintro rfl
      exact hz' (hT ht)
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, hy, h⟩ := key n z (mubStage_subset_succ n hn)
  exact Set.mem_iUnion₂.2 ⟨y, hy, hy, h⟩

end Smyth

end Setting

end TopologyViaLogic
