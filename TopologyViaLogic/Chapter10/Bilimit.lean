module

public import TopologyViaLogic.Chapter10.InverseLimit
public import TopologyViaLogic.Chapter10.StronglyAlgebraic

/-!
# Chapter 10, Exercises 10 and 11: bilimits

An `EPSystem` is a diagram of embedding-projection pairs over a directed set; the sequences of the
book are the case `ι = ℕ`, see `EPSystem.ofSeq`. `IsBilimit S j q` is an intrinsic description of
the bilimit `T` of `S`: the pairs `(j i, q i)` are embedding-projection pairs between `S.obj i` and
`T`, compatible with the connecting maps, and the join of the maps `q i ⨾ j i` is the identity of
`T`. The inverse limit is a bilimit in this sense (`EPSystem.isBilimit_lim`), and all the other
properties are derived from the description: the universal properties of Exercises 9 and 10,
uniqueness, and Exercise 11, that bilimits of spectral, spectral algebraic and strongly algebraic
locales and of Scott domains are of the same kind.

The last part of Exercise 11, on the frames `ΩDₙ` with their Scott topologies, is not formalized.
-/

@[expose] public section

open Order TopologicalSpace

universe u v u₁ v₁ w

namespace TopologyViaLogic

open TopSystem

/-- A diagram of topological systems and embedding-projection pairs over a preordered set. -/
structure EPSystem (ι : Type w) [Preorder ι] extends InvSystem.{u, v} ι where
  /-- The connecting embeddings. -/
  emb : ∀ {i j}, i ≤ j → Hom (obj i) (obj j)
  emb_trans : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k), emb (h.trans h') = emb h ⨾ emb h'
  isEP : ∀ {i j} (h : i ≤ j), IsEP (emb h) (proj h)

section

variable {ι : Type w} [Preorder ι] {S : EPSystem.{u, v} ι} {T : TopSystem.{u₁, v₁}}

/-- `T` is the bilimit of the system `S`, with embeddings `j i` and projections `q i`. -/
structure IsBilimit (S : EPSystem.{u, v} ι) (j : ∀ i, Hom (S.obj i) T)
    (q : ∀ i, Hom T (S.obj i)) : Prop where
  isEP : ∀ i, IsEP (j i) (q i)
  emb_comp : ∀ {i k} (h : i ≤ k), S.emb h ⨾ j k = j i
  proj_comp : ∀ {i k} (h : i ≤ k), q k ⨾ S.proj h = q i
  join : IsHomJoin (fun i => q i ⨾ j i) (Hom.id T)

namespace EPSystem

theorem emb_proj {i j : ι} (h : i ≤ j) : S.emb h ⨾ S.proj h = Hom.id (S.obj i) :=
  (S.isEP h).emb_proj

section Construction

/-- The composite of an embedding and a projection through a common upper bound does not depend on
the bound. -/
theorem emb_proj_indep {i k m m' : ι} (hi : i ≤ m) (hk : k ≤ m) (hm : m ≤ m') :
    S.emb (hi.trans hm) ⨾ S.proj (hk.trans hm) = S.emb hi ⨾ S.proj hk := by
  rw [S.emb_trans hi hm, S.proj_trans hk hm]
  calc (S.emb hi ⨾ S.emb hm) ⨾ (S.proj hm ⨾ S.proj hk)
      = S.emb hi ⨾ (S.emb hm ⨾ S.proj hm) ⨾ S.proj hk := rfl
    _ = S.emb hi ⨾ S.proj hk := by rw [S.emb_proj]; rfl

variable [IsDirectedOrder ι]

variable (S) in
/-- The map from `S.obj i` to `S.obj k` that goes through an upper bound of `i` and `k`. -/
noncomputable def across (i k : ι) : Hom (S.obj i) (S.obj k) :=
  S.emb (exists_ge_ge i k).choose_spec.1 ⨾ S.proj (exists_ge_ge i k).choose_spec.2

theorem across_eq {i k m : ι} (hi : i ≤ m) (hk : k ≤ m) :
    S.across i k = S.emb hi ⨾ S.proj hk := by
  obtain ⟨n, h1, h2⟩ := exists_ge_ge (exists_ge_ge i k).choose m
  exact (emb_proj_indep _ _ h1).symm.trans (emb_proj_indep hi hk h2)

theorem across_proj (i : ι) {k l : ι} (h : k ≤ l) : S.across i l ⨾ S.proj h = S.across i k := by
  obtain ⟨m, h1, h2⟩ := exists_ge_ge i l
  rw [across_eq h1 h2, across_eq h1 (h.trans h2), S.proj_trans h h2]
  rfl

variable (S) in
/-- Exercise 10: the embedding of `S.obj i` in the limit. -/
noncomputable def limEmb (i : ι) : Hom (S.obj i) S.lim :=
  InvSystem.limMap (fun k => S.across i k) fun _ _ h => across_proj i h

theorem limEmb_q (i k : ι) : S.limEmb i ⨾ S.q k = S.across i k := InvSystem.limMap_q _ _ k

theorem isEP_limEmb (i : ι) : IsEP (S.limEmb i) (S.q i) where
  emb_proj := by rw [limEmb_q, across_eq le_rfl le_rfl, S.emb_proj]
  proj_emb := InvSystem.hom_lim_le_iff.2 fun k => by
    obtain ⟨m, h1, h2⟩ := exists_ge_ge i k
    have h : S.q i ⨾ S.limEmb i ⨾ S.q k =
        S.q m ⨾ (S.proj h1 ⨾ S.emb h1) ⨾ S.proj h2 := by
      rw [Hom.andThen_assoc, limEmb_q, across_eq h1 h2, ← S.q_proj h1]
      rfl
    rw [h]
    calc S.q m ⨾ (S.proj h1 ⨾ S.emb h1) ⨾ S.proj h2
        ≤ S.q m ⨾ Hom.id _ ⨾ S.proj h2 :=
          Hom.andThen_mono (Hom.andThen_mono le_rfl (S.isEP h1).proj_emb) le_rfl
      _ = Hom.id S.lim ⨾ S.q k := S.q_proj h2

/-- Exercise 10: the limit of a system of embedding-projection pairs is its bilimit. It is not
necessary to assume that the systems are locales. -/
theorem isBilimit_lim [Nonempty ι] : IsBilimit S S.limEmb S.q where
  isEP := isEP_limEmb
  emb_comp {i k} h := InvSystem.hom_lim_ext fun l => by
    obtain ⟨m, h1, h2⟩ := exists_ge_ge k l
    rw [Hom.andThen_assoc, limEmb_q, limEmb_q, across_eq h1 h2, across_eq (h.trans h1) h2,
      S.emb_trans h h1]
    rfl
  proj_comp h := S.q_proj h
  join := by
    classical
    refine .of_le (fun i => (isEP_limEmb i).proj_emb) fun U => ?_
    have hfin (F : Finset S.Gen) : ∃ g, F.inf S.limGen = S.limGen g := by
      induction F using Finset.induction_on with
      | empty => exact ⟨⟨Classical.arbitrary ι, ⊤⟩, (map_top (S.limIn _)).symm⟩
      | insert g F _ ih =>
        obtain ⟨g', hg'⟩ := ih
        obtain ⟨m, h1, h2⟩ := exists_ge_ge g.1 g'.1
        have key {i : ι} (h : i ≤ m) (a : (S.obj i).Ω) :
            S.limIn i a = S.limIn m ((S.proj h).Ω a) :=
          (DFunLike.congr_fun (congrArg Hom.Ω (S.q_proj h)) a).symm
        refine ⟨⟨m, (S.proj h1).Ω g.2 ⊓ (S.proj h2).Ω g'.2⟩, ?_⟩
        rw [Finset.inf_insert, hg']
        change S.limIn g.1 g.2 ⊓ S.limIn g'.1 g'.2 = S.limIn m _
        rw [key h1, key h2, ← map_inf]
    obtain ⟨J, rfl⟩ := S.exists_eq_iSup U
    refine iSup_le fun F => ?_
    obtain ⟨⟨i, a⟩, hg⟩ := hfin F.1
    have h1 : (S.q i ⨾ S.limEmb i).Ω ((S.q i).Ω a) = (S.q i).Ω a :=
      congrArg (S.q i).Ω (emb_Ω_proj_Ω (isEP_limEmb i).emb_proj a)
    have h2 : (S.q i).Ω a ≤ ⨆ s : J, s.1.inf S.limGen :=
      hg.symm.trans_le (le_iSup (fun s : J => s.1.inf S.limGen) F)
    refine (hg.trans h1.symm).le.trans ((OrderHomClass.mono (S.q i ⨾ S.limEmb i).Ω h2).trans ?_)
    exact le_iSup (fun i => (S.q i ⨾ S.limEmb i).Ω (⨆ s : J, s.1.inf S.limGen)) i

end Construction

section Seq

variable {D : ℕ → TopSystem.{u, v}} (e : ∀ n, Hom (D n) (D (n + 1)))
  (p : ∀ n, Hom (D (n + 1)) (D n))

/-- The composites of the embeddings of a sequence. -/
def seqEmb {m n : ℕ} (h : m ≤ n) : Hom (D m) (D n) :=
  Nat.leRec (motive := fun n _ => Hom (D m) (D n)) (Hom.id (D m)) (fun n _ f => f ⨾ e n) h

theorem seqEmb_refl (n : ℕ) : seqEmb e (le_refl n) = Hom.id (D n) := Nat.leRec_self _ _

theorem seqEmb_succ {m n : ℕ} (h : m ≤ n) :
    seqEmb e (Nat.le_succ_of_le h) = seqEmb e h ⨾ e n := Nat.leRec_succ _ _ h

theorem seqEmb_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    seqEmb e (h.trans h') = seqEmb e h ⨾ seqEmb e h' := by
  induction n, h' using Nat.le_induction with
  | base => rw [seqEmb_refl]; rfl
  | succ n h' ih => rw [seqEmb_succ e h', ← Hom.andThen_assoc, ← ih, ← seqEmb_succ]

theorem seqEmb_self_succ (n : ℕ) : seqEmb e (Nat.le_succ n) = e n :=
  (seqEmb_succ e (le_refl n)).trans (by rw [seqEmb_refl]; rfl)

variable {e p}

/-- A sequence of embedding-projection pairs as a system. -/
def ofSeq (h : ∀ n, IsEP (e n) (p n)) : EPSystem.{u, v} ℕ where
  toInvSystem := InvSystem.ofSeq p
  emb := seqEmb e
  emb_trans := seqEmb_trans e
  isEP {m n} hmn := by
    change IsEP (seqEmb e hmn) (InvSystem.seqProj p hmn)
    induction n, hmn using Nat.le_induction with
    | base => rw [seqEmb_refl, InvSystem.seqProj_refl]; exact .refl _
    | succ n hmn ih =>
      rw [seqEmb_succ e hmn, InvSystem.seqProj_succ p hmn]
      exact ih.trans (h n)

theorem seqEmb_of_succ {E : TopSystem.{u₁, v₁}} {k : ∀ n, Hom (D n) E}
    (hk : ∀ n, e n ⨾ k (n + 1) = k n) {m n : ℕ} (h : m ≤ n) : seqEmb e h ⨾ k n = k m := by
  induction n, h using Nat.le_induction with
  | base => rw [seqEmb_refl]; rfl
  | succ n h ih => rw [seqEmb_succ e h, Hom.andThen_assoc, hk, ih]

/-- For sequences the compatibility conditions need only be checked on successive terms. -/
theorem isBilimit_ofSeq (h : ∀ n, IsEP (e n) (p n)) {j : ∀ n, Hom (D n) T} {q : ∀ n, Hom T (D n)}
    (hjq : ∀ n, IsEP (j n) (q n)) (hj : ∀ n, e n ⨾ j (n + 1) = j n)
    (hq : ∀ n, q (n + 1) ⨾ p n = q n) (H : IsHomJoin (fun n => q n ⨾ j n) (Hom.id T)) :
    IsBilimit (ofSeq h) j q :=
  ⟨hjq, seqEmb_of_succ hj, InvSystem.seqProj_of_succ p hq, H⟩

end Seq

end EPSystem

namespace IsBilimit

variable {j : ∀ i, Hom (S.obj i) T} {q : ∀ i, Hom T (S.obj i)} (h : IsBilimit S j q)
  {E : TopSystem.{u₁, v₁}}

include h

theorem emb_proj {i k : ι} (hik : i ≤ k) : j i ⨾ q k = S.emb hik := by
  rw [← h.emb_comp hik, Hom.andThen_assoc, (h.isEP k).emb_proj]
  rfl

theorem emb_proj' {i k : ι} (hik : i ≤ k) : j k ⨾ q i = S.proj hik := by
  rw [← h.proj_comp hik, ← Hom.andThen_assoc, (h.isEP k).emb_proj]
  rfl

/-- The maps `q i ⨾ k i` for a compatible family `k` of maps out of the `S.obj i`. -/
theorem monotone_proj_andThen {F : TopSystem.{u₁, v₁}} {k : ∀ i, Hom (S.obj i) F}
    (hk : ∀ i m (him : i ≤ m), S.emb him ⨾ k m = k i) : Monotone fun i => q i ⨾ k i :=
  fun i m him => by
    change q i ⨾ k i ≤ q m ⨾ k m
    rw [← h.proj_comp him, ← hk i m him]
    exact show q m ⨾ (S.proj him ⨾ S.emb him) ⨾ k m ≤ q m ⨾ Hom.id _ ⨾ k m from
      Hom.andThen_mono (Hom.andThen_mono le_rfl (S.isEP him).proj_emb) le_rfl

/-- The maps `r i ⨾ j i` for a compatible family `r` of maps into the `S.obj i`. -/
theorem monotone_andThen_emb {F : TopSystem.{u₁, v₁}} {r : ∀ i, Hom F (S.obj i)}
    (hr : ∀ i m (him : i ≤ m), r m ⨾ S.proj him = r i) : Monotone fun i => r i ⨾ j i :=
  fun i m him => by
    change r i ⨾ j i ≤ r m ⨾ j m
    rw [← h.emb_comp him, ← hr i m him]
    exact show r m ⨾ (S.proj him ⨾ S.emb him) ⨾ j m ≤ r m ⨾ Hom.id _ ⨾ j m from
      Hom.andThen_mono (Hom.andThen_mono le_rfl (S.isEP him).proj_emb) le_rfl

theorem monotone_idem : Monotone fun i => q i ⨾ j i :=
  h.monotone_proj_andThen fun _ _ him => h.emb_comp him

/-- Exercise 10: maps out of the bilimit are compared on the `S.obj i`. -/
theorem le_iff_emb {k k' : Hom T E} : k ≤ k' ↔ ∀ i, j i ⨾ k ≤ j i ⨾ k' :=
  ⟨fun hk _ => Hom.andThen_mono le_rfl hk, fun hk => (h.join.andThen_right k).le_of_forall
    fun i => (Hom.andThen_mono (le_refl (q i)) (hk i)).trans fun b =>
      (h.isEP i).proj_emb (k'.Ω b)⟩

/-- Exercise 9 (ii) for a bilimit: maps into it are compared after projection. -/
theorem le_iff_proj {r r' : Hom E T} : r ≤ r' ↔ ∀ i, r ⨾ q i ≤ r' ⨾ q i :=
  ⟨fun hr _ => Hom.andThen_mono hr le_rfl, fun hr => (h.join.andThen_left r).le_of_forall
    fun i => (Hom.andThen_mono (hr i) (le_refl (j i))).trans
      (Hom.andThen_mono (le_refl r') (h.isEP i).proj_emb)⟩

variable [IsDirectedOrder ι]

/-- If the family `k` is compatible, then the join of the `q i ⨾ k i` restricts to the `k i`. -/
theorem emb_andThen_join {k : ∀ i, Hom (S.obj i) E}
    (hk : ∀ i m (him : i ≤ m), S.emb him ⨾ k m = k i) {f : Hom T E}
    (hf : IsHomJoin (fun i => q i ⨾ k i) f) (hE : E.IsLocalic) (i : ι) : j i ⨾ f = k i := by
  have key {n : ι} (hin : i ≤ n) : j i ⨾ (q n ⨾ k n) = k i := by
    rw [← Hom.andThen_assoc, h.emb_proj hin, hk]
  refine hE.hom_antisymm ((hf.andThen_left (j i)).le_of_forall fun n => ?_) ?_
  · obtain ⟨m, h1, h2⟩ := exists_ge_ge i n
    exact (Hom.andThen_mono le_rfl (h.monotone_proj_andThen hk h2)).trans (key h1).le
  · exact (key le_rfl).ge.trans (Hom.andThen_mono le_rfl (hf.le i))

/-- If the family `r` is compatible, then the join of the `r i ⨾ j i` projects to the `r i`. -/
theorem join_andThen_proj {r : ∀ i, Hom E (S.obj i)}
    (hr : ∀ i m (him : i ≤ m), r m ⨾ S.proj him = r i) {f : Hom E T}
    (hf : IsHomJoin (fun i => r i ⨾ j i) f) (hT : T.IsLocalic) (i : ι) : f ⨾ q i = r i := by
  have key {n : ι} (hin : i ≤ n) : r n ⨾ j n ⨾ q i = r i := by
    rw [Hom.andThen_assoc, h.emb_proj' hin, hr]
  refine (hT.of_retract (h.isEP i).emb_proj).hom_antisymm
    ((hf.andThen_right (q i)).le_of_forall fun n => ?_) ?_
  · obtain ⟨m, h1, h2⟩ := exists_ge_ge i n
    exact (Hom.andThen_mono (h.monotone_andThen_emb hr h2) (le_refl (q i))).trans (key h1).le
  · exact (key le_rfl).ge.trans (Hom.andThen_mono (hf.le i) (le_refl (q i)))

variable [Nonempty ι]

/-- Exercise 10 (i): the bilimit is the colimit of the embeddings in the category of locales. -/
theorem existsUnique_desc (hE : E.IsLocalic) (k : ∀ i, Hom (S.obj i) E)
    (hk : ∀ i m (him : i ≤ m), S.emb him ⨾ k m = k i) : ∃! f : Hom T E, ∀ i, j i ⨾ f = k i := by
  obtain ⟨f, hf⟩ := hE.exists_isHomJoin (h.monotone_proj_andThen hk)
  refine ⟨f, h.emb_andThen_join hk hf hE, fun g hg => hE.hom_antisymm ?_ ?_⟩ <;>
    refine h.le_iff_emb.2 fun i => ?_ <;> rw [hg, h.emb_andThen_join hk hf hE]

/-- Exercise 9 (i) for a bilimit: it is the limit of the projections. -/
theorem existsUnique_lift (hT : T.IsLocalic) (r : ∀ i, Hom E (S.obj i))
    (hr : ∀ i m (him : i ≤ m), r m ⨾ S.proj him = r i) : ∃! f : Hom E T, ∀ i, f ⨾ q i = r i := by
  obtain ⟨f, hf⟩ := hT.exists_isHomJoin (h.monotone_andThen_emb hr)
  refine ⟨f, h.join_andThen_proj hr hf hT, fun g hg => hT.hom_antisymm ?_ ?_⟩ <;>
    refine h.le_iff_proj.2 fun i => ?_ <;> rw [hg, h.join_andThen_proj hr hf hT]

/-- Exercise 10 (ii): if the maps `k i` are reflective embeddings, then so is the map out of the
bilimit. -/
theorem exists_isEP (hT : T.IsLocalic) {k : ∀ i, Hom (S.obj i) E}
    (hk : ∀ i m (him : i ≤ m), S.emb him ⨾ k m = k i) {r : ∀ i, Hom E (S.obj i)}
    (hkr : ∀ i, IsEP (k i) (r i)) {f : Hom T E} (hf : ∀ i, j i ⨾ f = k i) :
    ∃ g : Hom E T, IsEP f g ∧ ∀ i, g ⨾ q i = r i := by
  have hr (i m) (him : i ≤ m) : r m ⨾ S.proj him = r i := by
    refine IsEP.proj_unique ?_ (hT.of_retract (h.isEP i).emb_proj).t0Space (hkr i)
    rw [← hk i m him]
    exact (S.isEP him).trans (hkr m)
  obtain ⟨g, hg⟩ := hT.exists_isHomJoin (h.monotone_andThen_emb hr)
  have hf' : IsHomJoin (fun i => q i ⨾ k i) f := by
    have := h.join.andThen_right f
    simpa only [Hom.andThen_assoc, hf, Hom.id_andThen] using this
  refine ⟨g, ⟨?_, ?_⟩, h.join_andThen_proj hr hg hT⟩
  · refine IsHomJoin.unique hT
      (hf'.andThen (h.monotone_proj_andThen hk) (h.monotone_andThen_emb hr) hg) ?_
    have key (i : ι) : (q i ⨾ k i) ⨾ (r i ⨾ j i) = q i ⨾ j i :=
      calc (q i ⨾ k i) ⨾ (r i ⨾ j i) = q i ⨾ (k i ⨾ r i) ⨾ j i := rfl
        _ = q i ⨾ j i := by rw [(hkr i).emb_proj]; rfl
    simpa only [key] using h.join
  · refine (hg.andThen (h.monotone_andThen_emb hr) (h.monotone_proj_andThen hk)
      hf').le_of_forall fun i => ?_
    calc (r i ⨾ j i) ⨾ (q i ⨾ k i) = r i ⨾ (j i ⨾ q i) ⨾ k i := rfl
      _ = r i ⨾ k i := by rw [(h.isEP i).emb_proj]; rfl
      _ ≤ Hom.id E := (hkr i).proj_emb

/-- Any two localic bilimits of a system are homeomorphic, compatibly with the embeddings and the
projections. -/
theorem exists_homeo {T' : TopSystem.{u₁, v₁}} {j' : ∀ i, Hom (S.obj i) T'}
    {q' : ∀ i, Hom T' (S.obj i)} (h' : IsBilimit S j' q') (hT : T.IsLocalic)
    (hT' : T'.IsLocalic) : ∃ e : Homeo T T', ∀ i, j i ⨾ e.hom = j' i ∧ e.hom ⨾ q' i = q i := by
  obtain ⟨f, hf, _⟩ := h.existsUnique_desc hT' j' fun _ _ him => h'.emb_comp him
  obtain ⟨g, hg, _⟩ := h'.existsUnique_desc hT j fun _ _ him => h.emb_comp him
  have hfg : f ⨾ g = Hom.id T := (h.existsUnique_desc hT j fun _ _ him => h.emb_comp him).unique
    (fun i => by rw [← Hom.andThen_assoc, hf, hg]) fun _ => rfl
  have hgf : g ⨾ f = Hom.id T' :=
    (h'.existsUnique_desc hT' j' fun _ _ him => h'.emb_comp him).unique
      (fun i => by rw [← Hom.andThen_assoc, hg, hf]) fun _ => rfl
  refine ⟨⟨f, g, hfg, hgf⟩, fun i => ⟨hf i, ?_⟩⟩
  obtain ⟨g', hg', hq⟩ := h'.exists_isEP hT' (fun _ _ him => h.emb_comp him) h.isEP hg
  have : g' = f := hg'.proj_unique hT'.t0Space ⟨hgf, hfg.le⟩
  exact this ▸ hq i

section Preservation

attribute [local instance] specPreorder

omit [IsDirectedOrder ι] [Nonempty ι] in
theorem Ω_eq_iSup (U : T.Ω) : U = ⨆ i, (q i).Ω ((j i).Ω U) := h.join U

/-- Every compact open of the bilimit comes from a stage of the construction, from which on it is
determined by its restrictions. -/
theorem exists_Ω_eq {a : T.Ω} (ha : IsCompactElement a) :
    ∃ i, ∀ m, i ≤ m → (q m).Ω ((j m).Ω a) = a := by
  have hmono : Monotone fun i => (q i).Ω ((j i).Ω a) := fun i m him => h.monotone_idem him a
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).1 ha
    (Set.range fun i => (q i).Ω ((j i).Ω a)) (Set.range_nonempty _)
    (directedOn_range.2 hmono.directed_le) (h.Ω_eq_iSup a).le
  exact ⟨i, fun m him => ((h.isEP m).proj_emb a).antisymm (hi.trans (hmono him))⟩

omit h [IsDirectedOrder ι] [Nonempty ι] in
theorem _root_.TopologyViaLogic.TopSystem.IsEP.isCompactElement_Ω_emb {D : TopSystem.{u, v}}
    {i : Hom D E} {p : Hom E D} (h : IsEP i p) {a : E.Ω} (ha : IsCompactElement a)
    (hpa : p.Ω (i.Ω a) = a) : IsCompactElement (i.Ω a) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at ha ⊢
  intro C hne hd hC
  obtain ⟨_, ⟨s, hs, rfl⟩, h'⟩ := ha (p.Ω '' C) (hne.image _)
    (hd.image_of_monotone (OrderHomClass.mono p.Ω)) (by
      rw [← map_sSup, ← hpa]
      exact OrderHomClass.mono p.Ω hC)
  exact ⟨s, hs, (h.Ω_proj_le_iff _ _).1 (hpa.trans_le h')⟩

omit h [IsDirectedOrder ι] [Nonempty ι] in
theorem _root_.TopologyViaLogic.TopSystem.IsEP.isCompletelyCoprime_Ω_emb {D : TopSystem.{u, v}}
    {i : Hom D E} {p : Hom E D} (h : IsEP i p) {a : E.Ω} (ha : IsCompletelyCoprime a)
    (hpa : p.Ω (i.Ω a) = a) : IsCompletelyCoprime (i.Ω a) := by
  intro C hC
  obtain ⟨_, ⟨s, hs, rfl⟩, h'⟩ := ha (p.Ω '' C) (by
      rw [← map_sSup, ← hpa]
      exact OrderHomClass.mono p.Ω hC)
  exact ⟨s, hs, (h.Ω_proj_le_iff _ _).1 (hpa.trans_le h')⟩

/-- Exercise 11: a bilimit of spectral locales is spectral. -/
theorem isSpectral (hT : T.IsLocalic) (hS : ∀ i, (S.obj i).IsSpectral) : T.IsSpectral := by
  have (i : ι) := (hS i).coherent
  refine ⟨hT, fun U => le_antisymm (sSup_le fun k hk => hk.2) ?_, ?_, fun a b ha hb => ?_⟩
  · conv_lhs => rw [h.Ω_eq_iSup U]
    refine iSup_le fun i => ?_
    rw [← IsCoherentFrame.sSup_compactsBelow ((j i).Ω U), map_sSup]
    refine sSup_le ?_
    rintro _ ⟨c, hc, rfl⟩
    exact le_sSup ⟨(h.isEP i).isCompactElement_Ω_proj hc.1, ((h.isEP i).Ω_adjoint _ _).2 hc.2⟩
  · rw [← map_top (q (Classical.arbitrary ι)).Ω]
    exact (h.isEP _).isCompactElement_Ω_proj IsCoherentFrame.top_compact
  · obtain ⟨i, hi⟩ := h.exists_Ω_eq ha
    obtain ⟨k, hk⟩ := h.exists_Ω_eq hb
    obtain ⟨m, h1, h2⟩ := exists_ge_ge i k
    rw [← hi m h1, ← hk m h2, ← map_inf]
    exact (h.isEP m).isCompactElement_Ω_proj (IsCoherentFrame.inf_compact _ _
      ((h.isEP m).isCompactElement_Ω_emb ha (hi m h1))
      ((h.isEP m).isCompactElement_Ω_emb hb (hk m h2)))

/-- Exercise 11: a bilimit of spectral algebraic locales is spectral algebraic. -/
theorem isSpectralAlgebraic (hT : T.IsLocalic) (hS : ∀ i, (S.obj i).IsSpectralAlgebraic) :
    T.IsSpectralAlgebraic := by
  classical
  refine ⟨h.isSpectral hT fun i => (hS i).toIsSpectral, fun a ha => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_Ω_eq ha
  obtain ⟨F, hF, hFa⟩ := (hS i).exists_coprimes _
    ((h.isEP i).isCompactElement_Ω_emb ha (hi i le_rfl))
  refine ⟨F.image (q i).Ω, fun p hp => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp
    exact (h.isEP i).isCompletelyCoprime_Ω_proj (hF c hc)
  · rw [Finset.sup_image, Function.id_comp, ← hi i le_rfl, ← hFa, map_finset_sup]
    rfl

/-- Exercise 11: a bilimit of Scott domains is a Scott domain. -/
theorem isScottDomain (hT : T.IsLocalic) (hS : ∀ i, (S.obj i).IsScottDomain) :
    T.IsScottDomain := by
  classical
  refine ⟨h.isSpectralAlgebraic hT fun i => (hS i).toIsSpectralAlgebraic, fun F hF => ?_⟩
  have H (F : Finset T.Ω) (hF : ∀ p ∈ F, IsCompletelyCoprime p) :
      ∃ i, ∀ p ∈ F, (q i).Ω ((j i).Ω p) = p := by
    induction F using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | insert p F _ ih =>
      obtain ⟨i, hi⟩ := ih fun p hp => hF p (Finset.mem_insert_of_mem hp)
      obtain ⟨k, hk⟩ := h.exists_Ω_eq (hF p (Finset.mem_insert_self _ _)).compact
      obtain ⟨m, h1, h2⟩ := exists_ge_ge i k
      refine ⟨m, fun p' hp' => ?_⟩
      rcases Finset.mem_insert.1 hp' with rfl | hp'
      · exact hk m h2
      · exact ((h.isEP m).proj_emb p').antisymm
          ((hi p' hp').ge.trans (h.monotone_idem h1 p'))
  obtain ⟨i, hi⟩ := H F hF
  have hFi : (q i).Ω ((F.image (j i).Ω).inf id) = F.inf id := by
    rw [map_finset_inf, Finset.inf_image]
    exact Finset.inf_congr rfl hi
  rw [← hFi]
  refine ((hS i).coprime_inf (F.image (j i).Ω) fun p hp => ?_).imp
    (h.isEP i).isCompletelyCoprime_Ω_proj fun h' => by rw [h', map_bot]
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp
  exact (h.isEP i).isCompletelyCoprime_Ω_emb (hF c hc) (hi c hc)

omit h in
/-- An embedding with a right adjoint maps minimal upper bounds to minimal upper bounds, and the
image contains all minimal upper bounds of its subsets. -/
theorem _root_.TopologyViaLogic.mubClosure_image_subset {X : Type u₁} {Y : Type v₁}
    [PartialOrder X] [PartialOrder Y] {f : X → Y} {g : Y → X} (hfg : ∀ x y, f x ≤ y ↔ x ≤ g y)
    (hgf : ∀ x, g (f x) = x) (A : Set X) : mubClosure (f '' A) ⊆ f '' mubClosure A := by
  refine mubClosure_subset (Set.image_mono subset_mubClosure) fun B hB hBf y hy => ?_
  have hle (x x' : X) : f x ≤ f x' ↔ x ≤ x' := by rw [hfg, hgf]
  have hB' {b : Y} (hb : b ∈ B) : f (g b) = b := by
    obtain ⟨c, _, rfl⟩ := hB hb
    rw [hgf]
  have hyy : f (g y) = y := ((hfg _ _).2 le_rfl).antisymm (hy.2 (fun b hb => by
    rw [← hB' hb, hle, ← hfg, hB' hb]
    exact hy.1 hb) ((hfg _ _).2 le_rfl))
  have hC : g '' B ⊆ mubClosure A := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hB hb
    rwa [hgf]
  obtain ⟨n, hn⟩ := exists_stage (hBf.image g) hC
  refine ⟨g y, Set.mem_iUnion.2 ⟨n + 1, _, hn, hBf.image g, ?_, fun x hx hxy => ?_⟩, hyy⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [← hfg, hB' hb]
    exact hy.1 hb
  · rw [← hle, hyy]
    refine hy.2 (fun b hb => ?_) ((hfg _ _).2 hxy)
    rw [← hB' hb, hle]
    exact hx ⟨b, hb, rfl⟩

/-- Every compact point of the bilimit comes from a stage of the construction. -/
theorem exists_pt_eq (hT : T.IsLocalic) {x : T.pt} (hx : IsCompactElement x) :
    ∃ i, ∀ m, i ≤ m → (j m).pt ((q m).pt x) = x := by
  have hmono {i m : ι} (him : i ≤ m) (y : T.pt) :
      T.Spec ((j i).pt ((q i).pt y)) ((j m).pt ((q m).pt y)) :=
    Hom.spec_of_le (h.monotone_idem him) y
  have hjoin : IsLUB (Set.range fun i => (j i).pt ((q i).pt x)) x := by
    refine IsDisjunction.isJoin fun a => ?_
    rw [Set.exists_range_iff]
    exact h.join.sat_iff
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx _ x (Set.range_nonempty _) (by
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
    obtain ⟨m, h1, h2⟩ := exists_ge_ge i k
    exact ⟨_, ⟨m, rfl⟩, hmono h1 x, hmono h2 x⟩) hjoin le_rfl
  exact ⟨i, fun m him => t0Space_iff.1 hT.t0Space _ _ ((h.isEP m).spec_emb_proj x)
    (Spec.trans hi (hmono him x))⟩

/-- Exercise 11: a bilimit of strongly algebraic locales is strongly algebraic. -/
theorem isStronglyAlgebraic (hT : T.IsLocalic) (hS : ∀ i, (S.obj i).IsStronglyAlgebraic) :
    T.IsStronglyAlgebraic := by
  classical
  have hsa := h.isSpectralAlgebraic hT fun i => (hS i).toIsSpectralAlgebraic
  refine ⟨hsa, fun A hA hAc => ?_⟩
  have H : ∃ i, ∀ x ∈ A, (j i).pt ((q i).pt x) = x := by
    induction A, hA using Set.Finite.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert x A _ _ ih =>
      obtain ⟨i, hi⟩ := ih fun y hy => hAc y (.inr hy)
      obtain ⟨k, hk⟩ := h.exists_pt_eq hT (hAc x (.inl rfl))
      obtain ⟨m, h1, h2⟩ := exists_ge_ge i k
      refine ⟨m, ?_⟩
      rintro y (rfl | hy)
      · exact hk m h2
      · refine t0Space_iff.1 hT.t0Space _ _ ((h.isEP m).spec_emb_proj y) ?_
        have := Hom.spec_of_le (h.monotone_idem h1) y
        change T.Spec ((j i).pt ((q i).pt y)) _ at this
        rwa [hi y hy] at this
  obtain ⟨i, hi⟩ := H
  let _ := hT.specPartialOrder
  let _ := (hS i).localic.specPartialOrder
  have hA' : A = (j i).pt '' ((q i).pt '' A) := by
    rw [Set.image_image]
    exact (Set.image_congr hi).trans (Set.image_id' A) |>.symm
  have hfin : (mubClosure ((q i).pt '' A)).Finite := by
    refine (hS i).finite_mubClosure _ (hA.image _) ?_
    rintro _ ⟨x, hx, rfl⟩ C y hne hd hC hxy
    have hjoin : (S.obj i).IsDisjunction C y :=
      ((hS i).localic.isJoin_iff_isDisjunction hne hd).1 hC
    obtain ⟨_, ⟨c, hc, rfl⟩, h'⟩ := hAc x hx ((j i).pt '' C) ((j i).pt y) (hne.image _) (by
      rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd', rfl⟩
      obtain ⟨e, he, h1, h2⟩ := hd c hc d hd'
      exact ⟨_, ⟨e, he, rfl⟩, (j i).spec_pt h1, (j i).spec_pt h2⟩) (hjoin.image (j i)).isJoin (by
        rw [← hi x hx]
        exact (j i).spec_pt hxy)
    refine ⟨c, hc, ((h.isEP i).spec_emb_iff _ _).1 ?_⟩
    rw [hi x hx]
    exact h'
  have := mubClosure_image_subset (h.isEP i).pt_adjoint (proj_pt_emb_pt (h.isEP i).emb_proj)
    ((q i).pt '' A)
  rw [← hA'] at this
  exact (hfin.image _).subset this

end Preservation

end IsBilimit

end

end TopologyViaLogic
