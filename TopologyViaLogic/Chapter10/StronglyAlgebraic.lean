module

public import TopologyViaLogic.Chapter10.MubClosure
public import TopologyViaLogic.Chapter10.ScottDomains

/-!
# Section 10.6, second part: strongly algebraic locales

A spectral algebraic locale is strongly algebraic if finite sets of compact points have finite
MUB-closures. We show that the function space of strongly algebraic locales is strongly algebraic
(Theorem 10.6.7) and that `D` is strongly algebraic iff `[D → D]` is algebraic (Theorem 10.6.8).

The book works with opens here, using the method of quasicoprimes (Lemma 10.6.6). We argue with
points: the compact elements of the function space are the step functions `f ∘ e`, where `e` is the
function of Lemma 10.6.2 for a finite MUB-closed set. The localic side of the section is in
`TopologyViaLogic.Chapter10.IcdClosed`.
-/

@[expose] public section

open Order

universe u v w u₁ v₁

namespace TopologyViaLogic

/-- Every finite set of compact elements has a finite MUB-closure. -/
def HasFiniteMubClosures (X : Type u) [Preorder X] : Prop :=
  ∀ S : Set X, S.Finite → (∀ s ∈ S, IsCompactElement s) → (mubClosure S).Finite

section Transport

variable {X : Type u} {Y : Type v}

theorem isCompactElement_map [Preorder X] [Preorder Y] (e : X ≃o Y) {k : X}
    (hk : IsCompactElement k) : IsCompactElement (e k) := by
  intro S y hne hd hy hky
  obtain ⟨_, ⟨s, hs, rfl⟩, hks⟩ := hk (e.symm '' S) (e.symm y) (hne.image _)
    (hd.image_of_monotone e.symm.monotone) (e.symm.isLUB_image'.2 hy) (e.le_symm_apply.2 hky)
  exact ⟨s, hs, e.le_symm_apply.1 hks⟩

theorem IsAlgebraicDcpo.orderIso [Preorder X] [Preorder Y] (h : IsAlgebraicDcpo X) (e : X ≃o Y) :
    IsAlgebraicDcpo Y := by
  have key (y : Y) : compactsBelow y = e '' compactsBelow (e.symm y) := by
    ext k
    constructor
    · exact fun hk => ⟨e.symm k, ⟨isCompactElement_map e.symm hk.1, e.symm.monotone hk.2⟩,
        e.apply_symm_apply k⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨isCompactElement_map e hk.1, e.le_symm_apply.1 hk.2⟩
  refine ⟨fun S hne hd => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, hx⟩ := h.dcpo (e.symm '' S) (hne.image _) (hd.image_of_monotone e.symm.monotone)
    exact ⟨e x, by simpa using (e.isLUB_image' (s := e.symm '' S)).2 hx⟩
  · rw [key]
    exact (h.nonempty _).image _
  · rw [key]
    exact (h.directed _).image_of_monotone e.monotone
  · rw [key, e.isLUB_image]
    exact h.isLUB _

theorem IsMub.orderIso [Preorder X] [Preorder Y] (e : X ≃o Y) {T : Set X} {x : X}
    (h : IsMub T x) : IsMub (e '' T) (e x) := by
  refine ⟨?_, fun y hy hyx => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact e.monotone (h.1 ht)
  · refine e.le_symm_apply.1 (h.2 (fun t ht => e.le_symm_apply.2 (hy ⟨t, ht, rfl⟩)) ?_)
    exact e.symm_apply_le.2 hyx

theorem HasFiniteMubClosures.orderIso [PartialOrder X] [PartialOrder Y]
    (h : HasFiniteMubClosures X) (e : X ≃o Y) : HasFiniteMubClosures Y := by
  intro S hf hS
  refine ((h (e.symm '' S) (hf.image _) ?_).image e).subset (mubClosure_subset ?_ ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact isCompactElement_map e.symm (hS s hs)
  · exact fun s hs => ⟨e.symm s, subset_mubClosure ⟨s, hs, rfl⟩, e.apply_symm_apply s⟩
  · intro T hT hTf y hy
    obtain ⟨n, hn⟩ := exists_stage (S := e.symm '' S) (hTf.image e.symm) (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hT ht
      rwa [e.symm_apply_apply])
    exact ⟨e.symm y, Set.mem_iUnion.2 ⟨n + 1, _, hn, hTf.image _, hy.orderIso e.symm⟩,
      e.apply_symm_apply y⟩

/-- To show that a dcpo is algebraic it suffices to have enough compact elements; these are then all
the compact elements. -/
theorem isAlgebraicDcpo_of_basis [PartialOrder X] (hX : IsDcpo X) (B : Set X)
    (hB : ∀ b ∈ B, IsCompactElement b) (h : ∀ x, {b ∈ B | b ≤ x}.Nonempty ∧
      DirectedOn (· ≤ ·) {b ∈ B | b ≤ x} ∧ IsLUB {b ∈ B | b ≤ x} x) :
    IsAlgebraicDcpo X ∧ ∀ k, IsCompactElement k → k ∈ B := by
  have hc (k : X) (hk : IsCompactElement k) : k ∈ B := by
    obtain ⟨b, hb, hkb⟩ := hk _ _ (h k).1 (h k).2.1 (h k).2.2 le_rfl
    exact hkb.antisymm hb.2 ▸ hb.1
  have key (x : X) : compactsBelow x = {b ∈ B | b ≤ x} :=
    Set.ext fun k => ⟨fun hk => ⟨hc k hk.1, hk.2⟩, fun hk => ⟨hB k hk.1, hk.2⟩⟩
  exact ⟨⟨hX, fun x => key x ▸ (h x).1, fun x => key x ▸ (h x).2.1, fun x => key x ▸ (h x).2.2⟩, hc⟩

end Transport

section Step

variable {X : Type u} {Y : Type v}

/-- `k` is a step function based on the finite MUB-closed set `M`: its values are compact, and each
value `k(x)` is attained at an element of `M` below `x`. -/
structure IsStepOn [Preorder X] [Preorder Y] (M : Set X) (k : ScottMap X Y) : Prop where
  closed : IsMubClosed M
  finite : M.Finite
  compact : ∀ m ∈ M, IsCompactElement (k.1 m)
  attained : ∀ x, ∃ m ∈ M, m ≤ x ∧ k.1 x = k.1 m

namespace IsStepOn

section Preorder

variable [Preorder X] [Preorder Y] {M : Set X} {k : ScottMap X Y}

theorem le_iff (hk : IsStepOn M k) {g : ScottMap X Y} : k ≤ g ↔ ∀ m ∈ M, k.1 m ≤ g.1 m := by
  refine ⟨fun h m _ => ScottMap.monotone_apply m h, fun h x => ?_⟩
  obtain ⟨m, hm, hmx, e⟩ := hk.attained x
  exact e.le.trans ((h m hm).trans (g.2.monotone hmx))

/-- Step functions are compact. -/
theorem isCompactElement (hY : IsDcpo Y) (hk : IsStepOn M k) : IsCompactElement k := by
  intro G g hne hd hg hle
  have hg := (ScottMap.isLUB_iff hY hne hd).1 hg
  obtain ⟨h, hh, H⟩ := hd.exists_forall_finset hne hk.finite.toFinset
    (P := fun m f => k.1 m ≤ f.1 m)
    (fun m _ _ h h' => h'.trans (ScottMap.monotone_apply m h)) fun m hm => by
      have hm := hk.finite.mem_toFinset.1 hm
      obtain ⟨_, ⟨f, hf, rfl⟩, hmf⟩ := hk.compact m hm _ _ (hne.image _)
        (hd.image_of_monotone (ScottMap.monotone_apply m)) (hg m) (ScottMap.monotone_apply m hle)
      exact ⟨f, hf, hmf⟩
  exact ⟨h, hh, hk.le_iff.2 fun m hm => H m (hk.finite.mem_toFinset.2 hm)⟩

theorem mono (hk : IsStepOn M k) {M' : Set X} (hM' : IsMubClosed M') (hf : M'.Finite)
    (h : M ⊆ M') : IsStepOn M' k where
  closed := hM'
  finite := hf
  compact x _ := by
    obtain ⟨m, hm, _, e⟩ := hk.attained x
    rw [e]
    exact hk.compact m hm
  attained x :=
    let ⟨m, hm, hmx, e⟩ := hk.attained x
    ⟨m, h hm, hmx, e⟩

end Preorder

end IsStepOn

variable [PartialOrder X] [PartialOrder Y] (hX : IsCoherentAlgebraic X) (hY : IsAlgebraicDcpo Y)

include hX

/-- A monotone assignment of compact elements to the elements of a finite MUB-closed set extends to
a step function. -/
theorem exists_isStepOn {M : Set X} (hM : IsMubClosed M) (hf : M.Finite) {h : X → Y}
    (hmono : MonotoneOn h M) (hc : ∀ m ∈ M, IsCompactElement (h m)) :
    ∃ k : ScottMap X Y, IsStepOn M k ∧ ∀ m ∈ M, k.1 m = h m := by
  let e := mubMap hX hM
  have he (x : X) : IsGreatest {m ∈ M | m ≤ x} (e.1 x) := isGreatest_mubMap hX hM hf x
  have hem {m : X} (hm : m ∈ M) : h (e.1 m) = h m := congrArg h (mubMap_of_mem hX hM hm)
  refine ⟨⟨fun x => h (e.1 x), fun S hne hd x hx => ⟨?_, fun y hy => ?_⟩⟩, ⟨hM, hf, fun m hm => ?_,
    fun x => ⟨e.1 x, (he x).1.1, (he x).1.2, (hem (he x).1.1).symm⟩⟩, fun m hm => hem hm⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hmono (he s).1.1 (he x).1.1 (e.2.monotone (hx.1 hs))
  · obtain ⟨s, hs, h1⟩ := hM.compact _ (he x).1.1 S x hne hd hx (he x).1.2
    exact (hmono (he x).1.1 (he s).1.1 ((he s).2 ⟨(he x).1.1, h1⟩)).trans (hy ⟨s, hs, rfl⟩)
  · change IsCompactElement (h (e.1 m))
    exact hem hm ▸ hc m hm

include hY

/-- Below a continuous function there are step functions satisfying any finite set of lower bounds
at points of the finite MUB-closed set `M`. -/
theorem exists_isStepOn_between {M : Set X} (hM : IsMubClosed M) (hf : M.Finite)
    (f : ScottMap X Y) (𝒞 : Finset (X × Y))
    (h𝒞 : ∀ c ∈ 𝒞, c.1 ∈ M ∧ IsCompactElement c.2 ∧ c.2 ≤ f.1 c.1) :
    ∃ k : ScottMap X Y, IsStepOn M k ∧ k ≤ f ∧ ∀ c ∈ 𝒞, c.2 ≤ k.1 c.1 := by
  classical
  have hub (C : Finset Y) (y : Y) : ∃ u, (∀ c ∈ C, IsCompactElement c ∧ c ≤ y) →
      IsCompactElement u ∧ u ≤ y ∧ ∀ c ∈ C, c ≤ u := by
    by_cases h : ∀ c ∈ C, IsCompactElement c ∧ c ≤ y
    · obtain ⟨u, hu, H⟩ := (hY.directed y).exists_forall_finset (hY.nonempty y) C
        (P := fun c u => c ≤ u) (fun _ _ _ h h' => h'.trans h) fun c hc => ⟨c, h c hc, le_rfl⟩
      exact ⟨u, fun _ => ⟨hu.1, hu.2, H⟩⟩
    · exact ⟨y, fun h' => (h h').elim⟩
  choose ub hub using hub
  have : Fintype M := hf.fintype
  let low (m : M) : Finset M := Finset.univ.filter fun m' => m' < m
  have hlow {m m' : M} : m' ∈ low m ↔ m' < m := by simp [low]
  let F (m : M) (ih : ∀ m' : M, m' < m → Y) : Y :=
    ub ((𝒞.filter fun c => c.1 = m.1).image Prod.snd ∪
      (low m).attach.image fun m' => ih m'.1 (hlow.1 m'.2)) (f.1 m.1)
  let h : M → Y := (wellFounded_lt (α := M)).fix F
  have hh (m : M) : h m = F m fun m' _ => h m' := (wellFounded_lt (α := M)).fix_eq F m
  have key (m : M) : IsCompactElement (h m) ∧ h m ≤ f.1 m.1 ∧
      (∀ c ∈ 𝒞, c.1 = m.1 → c.2 ≤ h m) ∧ ∀ m' < m, h m' ≤ h m := by
    induction m using (wellFounded_lt (α := M)).induction with
    | _ m ih =>
      obtain ⟨h1, h2, h3⟩ := hub ((𝒞.filter fun c => c.1 = m.1).image Prod.snd ∪
        (low m).attach.image fun m' => h m'.1) (f.1 m.1) (by
          intro c hc
          rcases Finset.mem_union.1 hc with hc | hc
          · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
            obtain ⟨hd, e⟩ := Finset.mem_filter.1 hd
            exact ⟨(h𝒞 d hd).2.1, e ▸ (h𝒞 d hd).2.2⟩
          · obtain ⟨m', _, rfl⟩ := Finset.mem_image.1 hc
            have hlt := hlow.1 m'.2
            exact ⟨(ih _ hlt).1, (ih _ hlt).2.1.trans (f.2.monotone hlt.le)⟩)
      rw [hh m]
      refine ⟨h1, h2, fun c hc e => h3 _ (Finset.mem_union_left _ ?_), fun m' hm' =>
        h3 _ (Finset.mem_union_right _ ?_)⟩
      · exact Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, e⟩, rfl⟩
      · exact Finset.mem_image.2 ⟨⟨m', hlow.2 hm'⟩,
          Finset.mem_attach _ _, rfl⟩
  let h' : X → Y := fun x => if hx : x ∈ M then h ⟨x, hx⟩ else f.1 x
  have hh' {m : X} (hm : m ∈ M) : h' m = h ⟨m, hm⟩ := dite_eq_left hm
  obtain ⟨k, hk, hkh⟩ := exists_isStepOn hX hM hf (h := h') (fun m hm n hn hmn => by
      rw [hh' hm, hh' hn]
      rcases hmn.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (key ⟨n, hn⟩).2.2.2 ⟨m, hm⟩ hlt) fun m hm => by
      rw [hh' hm]
      exact (key ⟨m, hm⟩).1
  refine ⟨k, hk, hk.le_iff.2 fun m hm => ?_, fun c hc => ?_⟩
  · rw [hkh m hm, hh' hm]
    exact (key ⟨m, hm⟩).2.1
  · have hm := (h𝒞 c hc).1
    rw [hkh _ hm, hh' hm]
    exact (key ⟨c.1, hm⟩).2.2.1 c hc rfl

/-- The remark before Theorem 10.6.8: if finite MUB-closures in `X` are finite, then the function
space `X → Y` is algebraic for every algebraic `Y`. Its compact elements are the step functions. -/
theorem HasFiniteMubClosures.scottMap_algebraic (hXf : HasFiniteMubClosures X) :
    IsAlgebraicDcpo (ScottMap X Y) ∧
      ∀ k : ScottMap X Y, IsCompactElement k → ∃ M, IsStepOn M k := by
  classical
  refine isAlgebraicDcpo_of_basis (ScottMap.isDcpo hY.dcpo) {k | ∃ M, IsStepOn M k}
    (fun k ⟨_, hk⟩ => hk.isCompactElement hY.dcpo) fun f => ⟨?_, ?_, fun k hk => hk.2, ?_⟩
  · obtain ⟨k, hk, hkf, _⟩ := exists_isStepOn_between hX hY
      (isMubClosed_mubClosure hX (S := ∅) (by simp)) (hXf ∅ Set.finite_empty (by simp)) f ∅
      (by simp)
    exact ⟨k, ⟨_, hk⟩, hkf⟩
  · rintro k ⟨⟨M, hk⟩, hkf⟩ l ⟨⟨N, hl⟩, hlf⟩
    have hc : ∀ s ∈ M ∪ N, IsCompactElement s := fun s hs =>
      hs.elim (hk.closed.compact s) (hl.closed.compact s)
    have hsub : M ∪ N ⊆ mubClosure (M ∪ N) := subset_mubClosure
    obtain ⟨g, hg, hgf, H⟩ := exists_isStepOn_between hX hY (isMubClosed_mubClosure hX hc)
      (hXf _ (hk.finite.union hl.finite) hc) f
      (hk.finite.toFinset.image (fun m => (m, k.1 m)) ∪
        hl.finite.toFinset.image fun m => (m, l.1 m)) (by
          intro c hc
          rcases Finset.mem_union.1 hc with hc | hc <;> obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
          · have hm := hk.finite.mem_toFinset.1 hm
            exact ⟨hsub (.inl hm), hk.compact m hm, ScottMap.monotone_apply m hkf⟩
          · have hm := hl.finite.mem_toFinset.1 hm
            exact ⟨hsub (.inr hm), hl.compact m hm, ScottMap.monotone_apply m hlf⟩)
    refine ⟨g, ⟨⟨_, hg⟩, hgf⟩, hk.le_iff.2 fun m hm => ?_, hl.le_iff.2 fun m hm => ?_⟩
    · exact H (m, k.1 m) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (hk.finite.mem_toFinset.2 hm)))
    · exact H (m, l.1 m) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hl.finite.mem_toFinset.2 hm)))
  · refine fun g hg => (ScottMap.le_iff_of_algebraic hX.toIsAlgebraicDcpo).2 fun x hx => ?_
    refine hY.le_iff.2 fun c hc hcf => ?_
    have hc' : ∀ s ∈ ({x} : Set X), IsCompactElement s := by
      rintro _ rfl
      exact hx
    obtain ⟨k, hk, hkf, H⟩ := exists_isStepOn_between hX hY (isMubClosed_mubClosure hX hc')
      (hXf _ (Set.finite_singleton x) hc') f {(x, c)} (by
        intro d hd
        rw [Finset.mem_singleton.1 hd]
        exact ⟨subset_mubClosure rfl, hc, hcf⟩)
    exact (H (x, c) (Finset.mem_singleton_self _)).trans
      (ScottMap.monotone_apply x (hg ⟨⟨_, hk⟩, hkf⟩))

omit hY in
/-- Theorem 10.6.7, for the points: if finite sets of compact elements of `X` and `Y` have finite
MUB-closures, then the same holds for the function space. -/
theorem HasFiniteMubClosures.scottMap (hXf : HasFiniteMubClosures X) (hY : IsCoherentAlgebraic Y)
    (hYf : HasFiniteMubClosures Y) : HasFiniteMubClosures (ScottMap X Y) := by
  classical
  intro S hSf hS
  have hstep := (hXf.scottMap_algebraic hX hY.toIsAlgebraicDcpo).2
  choose! B hB using fun k (hk : k ∈ S) => hstep k (hS k hk)
  have hBc : ∀ s ∈ ⋃ k ∈ S, B k, IsCompactElement s := fun s hs =>
    let ⟨k, hk, hs⟩ := Set.mem_iUnion₂.1 hs
    (hB k hk).closed.compact s hs
  have hM := isMubClosed_mubClosure hX hBc
  have hMf := hXf _ (hSf.biUnion fun k hk => (hB k hk).finite) hBc
  let M := mubClosure (⋃ k ∈ S, B k)
  have hSM (k) (hk : k ∈ S) : IsStepOn M k := (hB k hk).mono hM hMf
    ((Set.subset_biUnion_of_mem (u := B) hk).trans subset_mubClosure)
  have hVc : ∀ y ∈ ⋃ k ∈ S, k.1 '' M, IsCompactElement y := by
    intro y hy
    obtain ⟨k, hk, m, hm, rfl⟩ := Set.mem_iUnion₂.1 hy
    exact (hSM k hk).compact m hm
  have hN := isMubClosed_mubClosure hY hVc
  have hNf := hYf _ (hSf.biUnion fun k _ => hMf.image k.1) hVc
  let N := mubClosure (⋃ k ∈ S, k.1 '' M)
  let H : Set (ScottMap X Y) := {k | IsStepOn M k ∧ ∀ m ∈ M, k.1 m ∈ N}
  have hHf : H.Finite := by
    have : Finite M := hMf
    refine Set.Finite.of_injOn (f := fun k : ScottMap X Y => fun m : M => k.1 m.1)
      (t := {g | ∀ m, g m ∈ N}) (fun k hk m => hk.2 m.1 m.2) (fun k hk l hl h => ?_)
      (Set.Finite.pi' fun _ => hNf)
    exact (hk.1.le_iff.2 fun m hm => (congrFun h ⟨m, hm⟩).le).antisymm
      (hl.1.le_iff.2 fun m hm => (congrFun h ⟨m, hm⟩).ge)
  refine hHf.subset (mubClosure_subset (fun k hk => ⟨hSM k hk, fun m hm =>
    subset_mubClosure (Set.mem_iUnion₂.2 ⟨k, hk, m, hm, rfl⟩)⟩) fun T hT _ h hh => ?_)
  let e := mubMap hX hM
  let e' := mubMap hY hN
  have he (x : X) : IsGreatest {m ∈ M | m ≤ x} (e.1 x) := isGreatest_mubMap hX hM hMf x
  let h' : ScottMap X Y := e'.comp (h.comp e)
  have h1 : h' ≤ h := fun x => (mubMap_le hY hN _).trans (h.2.monotone (mubMap_le hX hM x))
  have h2 : h ≤ h' := hh.2 (fun t ht x => by
    obtain ⟨m, hm, hmx, eq⟩ := (hT ht).1.attained x
    refine eq.le.trans ((mubMap_of_mem hY hN ((hT ht).2 m hm)).ge.trans (e'.2.monotone ?_))
    exact (ScottMap.monotone_apply m (hh.1 ht)).trans (h.2.monotone ((he x).2 ⟨hm, hmx⟩))) h1
  have h3 (x : X) : h.1 x = h.1 (e.1 x) := by
    refine le_antisymm ?_ (h.2.monotone (mubMap_le hX hM x))
    exact (ScottMap.monotone_apply x h2).trans (mubMap_le hY hN _)
  have h4 (x : X) : h.1 x ∈ N := by
    have : h.1 x = e'.1 (h.1 (e.1 x)) :=
      (ScottMap.monotone_apply x h2).antisymm (ScottMap.monotone_apply x h1)
    rw [this]
    exact (isGreatest_mubMap hY hN hNf _).1.1
  exact ⟨⟨hM, hMf, fun m _ => hN.compact _ (h4 m), fun x =>
    ⟨e.1 x, (he x).1.1, (he x).1.2, h3 x⟩⟩, fun m _ => h4 m⟩

end Step

namespace TopSystem

attribute [local instance] specPreorder

variable {D : TopSystem.{u, v}} {E : TopSystem.{u₁, v₁}}

/-- Definition 10.6.4: strongly algebraic locales. -/
structure IsStronglyAlgebraic (D : TopSystem.{u, v}) : Prop extends D.IsSpectralAlgebraic where
  finite_mubClosure : HasFiniteMubClosures D.pt

theorem IsSpectralAlgebraic.isCoherentAlgebraic (hD : D.IsSpectralAlgebraic) :
    IsCoherentAlgebraic D.pt := ⟨hD.isAlgebraicDcpo_pt, hD.twoThirdsSFP⟩

section Cop

variable (hD : D.IsSpectralAlgebraic)

/-- The compact coprime open `↑k` corresponding to a compact point `k`. -/
noncomputable def IsSpectralAlgebraic.cop (k : Compacts D.pt) : D.Ω :=
  (hD.isCompactElement_pt_iff.1 k.2).choose

theorem IsSpectralAlgebraic.isCompletelyCoprime_cop (k : Compacts D.pt) :
    IsCompletelyCoprime (hD.cop k) := (hD.isCompactElement_pt_iff.1 k.2).choose_spec.1

theorem IsSpectralAlgebraic.cop_le_iff {k : Compacts D.pt} {a : D.Ω} :
    hD.cop k ≤ a ↔ D.sat k.1 a := ((hD.isCompactElement_pt_iff.1 k.2).choose_spec.2 a).symm

theorem IsSpectralAlgebraic.sat_cop {k : Compacts D.pt} {y : D.pt} :
    D.sat y (hD.cop k) ↔ k.1 ≤ y :=
  ⟨fun h _ ha => sat_mono (hD.cop_le_iff.2 ha) h, fun h => h _ (hD.cop_le_iff.1 le_rfl)⟩

theorem IsSpectralAlgebraic.exists_cop {p : D.Ω} (hp : IsCompletelyCoprime p) :
    ∃ k, hD.cop k = p := by
  refine ⟨⟨hD.localic.coprimePoint hp, hD.localic.isCompactElement_coprimePoint hp⟩, ?_⟩
  exact hD.toIsSpectral.isSpatial.ext fun y =>
    hD.sat_cop.trans (hD.localic.coprimePoint_spec_iff hp)

end Cop

/-- A spectral locale with enough compact coprimes is spectral algebraic. -/
theorem IsSpectral.isSpectralAlgebraic_of_sat (hD : D.IsSpectral)
    (h : ∀ x a, D.sat x a → ∃ p, IsCompletelyCoprime p ∧ p ≤ a ∧ D.sat x p) :
    D.IsSpectralAlgebraic := by
  refine ⟨hD, fun a ha => ?_⟩
  obtain ⟨T, hT, h⟩ := ha.exists_finset_sup_eq (S := {p | IsCompletelyCoprime p ∧ p ≤ a})
    (le_antisymm (sSup_le fun p hp => hp.2) (hD.isSpatial.le_of_forall_sat fun x hx =>
      let ⟨p, h1, h2, h3⟩ := h x a hx
      (sat_sSup _).2 ⟨p, ⟨h1, h2⟩, h3⟩))
  exact ⟨T, fun p hp => (hT hp).1, h⟩

section FunSpace

variable (hD : D.IsSpectralAlgebraic) (hE : E.IsSpectralAlgebraic)

/-- Opens of the function space corresponding to a step function: the extent of the open is
`↑k`. -/
theorem exists_open_of_isStepOn {M : Set D.pt} {k : Hom D E}
    (hk : IsStepOn M (funSpaceIso hD hE k)) :
    ∃ U : (funSpace D E).Ω, ∀ f, (funSpace D E).sat f U ↔ (funSpace D E).Spec k f := by
  classical
  refine ⟨hk.finite.toFinset.attach.inf fun m =>
    ptOpen m.1 (hE.cop ⟨k.pt m.1, hk.compact m.1 (hk.finite.mem_toFinset.1 m.2)⟩), fun f => ?_⟩
  refine sat_inf_iff.trans (Iff.trans ?_ (funSpaceIso hD hE).le_iff_le)
  rw [hk.le_iff]
  exact ⟨fun h m hm => hE.sat_cop.1 (h ⟨m, hk.finite.mem_toFinset.2 hm⟩ (Finset.mem_attach _ _)),
    fun h m _ => hE.sat_cop.2 (h m.1 (hk.finite.mem_toFinset.1 m.2))⟩

/-- The compact points of the function space are the step functions. -/
theorem isCompactElement_funSpace_iff (hDf : HasFiniteMubClosures D.pt) {k : Hom D E} :
    IsCompactElement (α := (funSpace D E).pt) k ↔ ∃ M, IsStepOn M (funSpaceIso hD hE k) := by
  let _ := hD.localic.specPartialOrder
  let _ := hE.localic.specPartialOrder
  constructor
  · exact fun h => (hDf.scottMap_algebraic hD.isCoherentAlgebraic hE.isAlgebraicDcpo_pt).2 _
      (isCompactElement_map (funSpaceIso hD hE) h)
  · rintro ⟨M, hM⟩
    have := isCompactElement_map (funSpaceIso hD hE).symm
      (hM.isCompactElement hE.localic.isDcpo_pt)
    exact (funSpaceIso hD hE).symm_apply_apply k ▸ this

include hD hE in
theorem isAlgebraicDcpo_funSpace (hDf : HasFiniteMubClosures D.pt) :
    IsAlgebraicDcpo (funSpace D E).pt :=
  let _ := hD.localic.specPartialOrder
  let _ := hE.localic.specPartialOrder
  (hDf.scottMap_algebraic hD.isCoherentAlgebraic hE.isAlgebraicDcpo_pt).1.orderIso
    (funSpaceIso hD hE).symm

/-- The remark before Theorem 10.6.8: if `D` is strongly algebraic and `E` is spectral algebraic,
then `[D → E]` is (spectral) algebraic. -/
theorem IsStronglyAlgebraic.isSpectralAlgebraic_funSpace (hD : D.IsStronglyAlgebraic)
    (hE : E.IsSpectralAlgebraic) : (funSpace D E).IsSpectralAlgebraic := by
  have hD' := hD.toIsSpectralAlgebraic
  have hS := isSpectral_funSpace hD' hE
  refine hS.isSpectralAlgebraic_of_sat fun f U hf => ?_
  have hA := isAlgebraicDcpo_funSpace hD' hE hD.finite_mubClosure
  obtain ⟨k, hk, hkU⟩ := (hS.localic.isScottOpen_extent U).inacc _ (hA.nonempty f) (hA.directed f) f
    (hA.isLUB f) hf
  obtain ⟨M, hM⟩ := (isCompactElement_funSpace_iff hD' hE hD.finite_mubClosure).1 hk.1
  obtain ⟨V, hV⟩ := exists_open_of_isStepOn hD' hE hM
  exact ⟨V, isSpatial_funSpace.isCompletelyCoprime hV,
    isSpatial_funSpace.le_of_forall_sat fun g hg => (hV g).1 hg U hkU, (hV f).2 hk.2⟩

/-- Theorem 10.6.7: the function space of strongly algebraic locales is strongly algebraic. -/
theorem IsStronglyAlgebraic.funSpace (hD : D.IsStronglyAlgebraic) (hE : E.IsStronglyAlgebraic) :
    (TopSystem.funSpace D E).IsStronglyAlgebraic := by
  have hF := hD.isSpectralAlgebraic_funSpace hE.toIsSpectralAlgebraic
  let _ := hD.localic.specPartialOrder
  let _ := hE.localic.specPartialOrder
  let _ := hF.localic.specPartialOrder
  exact ⟨hF, (hD.finite_mubClosure.scottMap hD.toIsSpectralAlgebraic.isCoherentAlgebraic
    hE.toIsSpectralAlgebraic.isCoherentAlgebraic hE.finite_mubClosure).orderIso
      (funSpaceIso hD.toIsSpectralAlgebraic hE.toIsSpectralAlgebraic).symm⟩

/-- Theorem 10.6.8: a spectral algebraic locale `D` is strongly algebraic iff `[D → D]` is
algebraic. The latter can be understood for the dcpo of points or for the locale. -/
theorem IsSpectralAlgebraic.isStronglyAlgebraic_tfae (hD : D.IsSpectralAlgebraic) :
    List.TFAE [D.IsStronglyAlgebraic, (TopSystem.funSpace D D).IsStronglyAlgebraic,
      (TopSystem.funSpace D D).IsSpectralAlgebraic, IsAlgebraicDcpo (TopSystem.funSpace D D).pt,
      IsAlgebraicDcpo (ScottMap D.pt D.pt)] := by
  tfae_have 1 → 2 := fun h => h.funSpace h
  tfae_have 2 → 3 := fun h => h.toIsSpectralAlgebraic
  tfae_have 3 → 4 := fun h => h.isAlgebraicDcpo_pt
  tfae_have 4 → 5 := fun h => h.orderIso (funSpaceIso hD hD)
  tfae_have 5 → 1 := fun h =>
    let _ := hD.localic.specPartialOrder
    ⟨hD, fun _ hf hS => finite_mubClosure_of_algebraic hD.isCoherentAlgebraic h hf hS⟩
  tfae_finish

/-- Theorem 10.6.8. -/
theorem IsSpectralAlgebraic.isStronglyAlgebraic_iff (hD : D.IsSpectralAlgebraic) :
    D.IsStronglyAlgebraic ↔ (TopSystem.funSpace D D).IsSpectralAlgebraic :=
  hD.isStronglyAlgebraic_tfae.out 1 3

end FunSpace

/-- In a Scott domain, minimal upper bounds are least upper bounds; hence Scott domains are strongly
algebraic. -/
theorem IsScottDomain.isStronglyAlgebraic (hD : D.IsScottDomain) : D.IsStronglyAlgebraic :=
  hD.toIsSpectralAlgebraic.isStronglyAlgebraic_iff.2 (hD.funSpace hD).toIsSpectralAlgebraic

end TopSystem

end TopologyViaLogic
