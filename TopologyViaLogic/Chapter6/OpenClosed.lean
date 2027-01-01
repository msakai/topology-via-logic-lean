module

public import TopologyViaLogic.Chapter6.Sublocale
public import TopologyViaLogic.Chapter6.Sum

/-!
# Chapter 6, Exercises 5 and 6: open and closed sublocales, and the operations on sublocales

An open `U` of a locale gives an open sublocale `o(U)` and a closed sublocale `c(U)`. We define
them by their nuclei, `openNucleus U` and `closedNucleus U`, and describe them in terms of all the
representations of Theorem 6.2.9.

Exercise 6 asks how the lattice and Heyting operations on nuclei are expressed in the other
representations. The question is open-ended; the last section collects some answers. Remember that a
larger nucleus means a smaller sublocale.
-/

@[expose] public section

open Order OrderDual

universe u v w u₁

namespace TopologyViaLogic

variable {A : Type u} [Frame A] {U V a b : A}

section Definitions

/-- Exercise 5. The nucleus of the open sublocale `o(U)`. -/
def openNucleus (U : A) : Nucleus A where
  toFun a := U ⇨ a
  map_inf' _ _ := himp_inf_distrib _ _ _
  idempotent' a := by rw [himp_himp, inf_idem]
  le_apply' _ := le_himp

/-- Exercise 5. The nucleus of the closed sublocale `c(U)`. -/
def closedNucleus (U : A) : Nucleus A where
  toFun a := U ⊔ a
  map_inf' _ _ := sup_inf_left _ _ _
  idempotent' a := by rw [← sup_assoc, sup_idem]
  le_apply' _ := le_sup_right

theorem openNucleus_apply : openNucleus U a = U ⇨ a := rfl

theorem closedNucleus_apply : closedNucleus U a = U ⊔ a := rfl

/-- Exercise 5. The congruence preorder that defines `o(U)`. -/
theorem le_openNucleus_iff : a ≤ openNucleus U b ↔ a ⊓ U ≤ b := le_himp_iff

/-- Exercise 5. The congruence preorder that defines `c(U)`. -/
theorem le_closedNucleus_iff : a ≤ closedNucleus U b ↔ a ≤ b ⊔ U := by
  rw [closedNucleus_apply, sup_comm]

end Definitions

section Subspaces

variable {D : TopSystem.{v, u}}

/-- Exercise 5. The subspace on a set `Y` of points of `D` has the opens of `D` modulo the
congruence preorder (*), that is `extent a ∩ Y ⊆ extent b ∩ Y`. -/
theorem spatMap_restrict_le_iff (Y : Set D.pt) (a b : D.Ω) :
    (D.restrict Y).spatMap.Ω a ≤ (D.restrict Y).spatMap.Ω b ↔
      D.extent a ∩ Y ⊆ D.extent b ∩ Y :=
  ⟨fun h x hx => ⟨@h ⟨x, hx.2⟩ hx.1, hx.2⟩, fun h x hx => (h ⟨hx, x.2⟩).1⟩

/-- Exercise 5. The preorder (*) for an open set of points of a spatial system. -/
theorem TopSystem.IsSpatial.inter_extent_subset_iff (hD : D.IsSpatial) (U a b : D.Ω) :
    D.extent a ∩ D.extent U ⊆ D.extent b ∩ D.extent U ↔ a ⊓ U ≤ b := by
  constructor
  · exact fun h => hD.le_of_forall_sat fun x hx => (h (TopSystem.sat_inf.1 hx)).1
  · exact fun h x hx => ⟨TopSystem.sat_mono h (TopSystem.sat_inf.2 hx), hx.2⟩

/-- Exercise 5. The preorder (*) for a closed set of points of a spatial system. -/
theorem TopSystem.IsSpatial.inter_compl_extent_subset_iff (hD : D.IsSpatial) (U a b : D.Ω) :
    D.extent a ∩ (D.extent U)ᶜ ⊆ D.extent b ∩ (D.extent U)ᶜ ↔ a ≤ b ⊔ U := by
  have key (x) : D.sat x (b ⊔ U) ↔ D.sat x b ∨ D.sat x U := Iff.of_eq (map_sup (D.sat x) b U)
  constructor
  · refine fun h => hD.le_of_forall_sat fun x hx => (key x).2 ?_
    by_cases hU : D.sat x U
    · exact .inr hU
    · exact .inl (h ⟨hx, hU⟩).1
  · exact fun h x hx => ⟨((key x).1 (TopSystem.sat_mono h hx.1)).resolve_right hx.2, hx.2⟩

end Subspaces

section Frames

/-- Exercise 5. The opens of `o(U)` are, as a poset, the elements of `A` below `U`. -/
def openIso (U : A) : Set.range (openNucleus U) ≃o Set.Iic U where
  toFun x := ⟨x.1 ⊓ U, inf_le_right⟩
  invFun y := ⟨U ⇨ y.1, y.1, rfl⟩
  left_inv := by
    rintro ⟨_, a, rfl⟩
    refine Subtype.ext ?_
    change U ⇨ (U ⇨ a) ⊓ U = U ⇨ a
    rw [himp_inf_self, himp_inf_distrib, himp_self, inf_top_eq]
  right_inv y := Subtype.ext <| by
    change (U ⇨ y.1) ⊓ U = y.1
    rw [himp_inf_self, inf_eq_left.2 y.2]
  map_rel_iff' := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    change (U ⇨ a) ⊓ U ≤ (U ⇨ b) ⊓ U ↔ U ⇨ a ≤ U ⇨ b
    refine Iff.trans ?_ le_himp_iff.symm
    rw [himp_inf_self U b, le_inf_iff]
    exact and_iff_left inf_le_right

/-- Exercise 5. Seen in `A`, the isomorphism `openIso` preserves all joins. -/
theorem coe_openIso_sSup (S : Set (Set.range (openNucleus U))) :
    (openIso U (sSup S) : A) = sSup ((fun x => (openIso U x : A)) '' S) := by
  rw [map_sSup, Set.Iic.coe_sSup, Set.image_image]

/-- Exercise 5. It preserves all nonempty meets. -/
theorem coe_openIso_sInf {S : Set (Set.range (openNucleus U))} (hS : S.Nonempty) :
    (openIso U (sInf S) : A) = sInf ((fun x => (openIso U x : A)) '' S) := by
  obtain ⟨x, hx⟩ := hS
  have h : sInf ((fun x => (openIso U x : A)) '' S) ≤ U :=
    (sInf_le (Set.mem_image_of_mem _ hx)).trans (openIso U x).2
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (openIso U).monotone (sInf_le hy)
  · have : (openIso U).symm ⟨_, h⟩ ≤ sInf S := le_sInf fun y hy =>
      (openIso U).symm_apply_le.2 (sInf_le (Set.mem_image_of_mem (fun x => (openIso U x : A)) hy))
    exact (openIso U).symm_apply_le.1 this

/-- Exercise 5. The empty meet of `o(U)` corresponds to `U`. -/
theorem coe_openIso_top : (openIso U ⊤ : A) = U := congrArg Subtype.val (map_top (openIso U))

/-- Exercise 5. The opens of `c(U)` are, as a poset, the elements of `A` above `U`. -/
theorem range_closedNucleus : Set.range (closedNucleus U) = Set.Ici U :=
  Set.ext fun _ => Nucleus.mem_range.trans sup_eq_right

/-- Exercise 5. Meets in `c(U)` are those of `A`. This is so in every sublocale. -/
theorem coe_sInf_range (n : Nucleus A) (S : Set (Set.range n)) :
    ((sInf S : Set.range n) : A) = sInf (Subtype.val '' S) :=
  n.giRestrict.gc.u_sInf.trans sInf_image.symm

/-- Exercise 5. Nonempty joins in `c(U)` are those of `A`. -/
theorem coe_sSup_range_closedNucleus {S : Set (Set.range (closedNucleus U))} (hS : S.Nonempty) :
    ((sSup S : Set.range (closedNucleus U)) : A) = sSup (Subtype.val '' S) := by
  rw [coe_sSup_range]
  obtain ⟨x, hx⟩ := hS
  have hx' : U ≤ x.1 := range_closedNucleus.subset x.2
  exact sup_eq_right.2 (hx'.trans (le_sSup ⟨x, hx, rfl⟩))

/-- Exercise 5. The empty join of `c(U)` is `U`. -/
theorem coe_bot_range_closedNucleus : ((⊥ : Set.range (closedNucleus U)) : A) = U := by
  rw [← sSup_empty, coe_sSup_range, Set.image_empty, sSup_empty]
  exact sup_bot_eq U

end Frames

section Relations

/-- Exercise 5. `o(U)` is obtained by imposing the relation `U = ⊤`. -/
theorem relNucleus_eq_openNucleus : relNucleus (fun a b => a = ⊤ ∧ b = U) = openNucleus U := by
  refine le_antisymm (sInf_le ?_) fun a => ?_
  · rintro _ _ ⟨rfl, rfl⟩
    exact le_openNucleus_iff.2 inf_le_right
  · have h := le_relNucleus (R := fun a b : A => a = ⊤ ∧ b = U) ⟨rfl, rfl⟩
    refine le_trans ?_ ((relNucleus _).monotone (himp_inf_self U a ▸ inf_le_left : (U ⇨ a) ⊓ U ≤ a))
    rw [map_inf, top_le_iff.1 h, inf_top_eq]
    exact Nucleus.le_apply

/-- Exercise 5. `c(U)` is obtained by imposing the relation `U = ⊥`. -/
theorem relNucleus_eq_closedNucleus :
    relNucleus (fun a b => a = U ∧ b = ⊥) = closedNucleus U := by
  refine le_antisymm (sInf_le ?_) fun a => sup_le ?_ Nucleus.le_apply
  · rintro _ _ ⟨rfl, rfl⟩
    exact le_closedNucleus_iff.2 le_sup_right
  · exact (le_relNucleus (R := fun a b : A => a = U ∧ b = ⊥) ⟨rfl, rfl⟩).trans
      ((relNucleus _).monotone bot_le)

variable {G : Type u₁} {R : FreeFrame G → FreeFrame G → Prop} {γ : G → A}

/-- If `A` is presented by `R`, then imposing further relations `S` on `A` gives the frame that is
presented by `R` and `S` together. -/
theorem IsPresentedBy.restrict_relNucleus (hγ : IsPresentedBy R γ)
    (S : FreeFrame G → FreeFrame G → Prop) :
    let n := relNucleus fun a b => ∃ x y, S x y ∧ FreeFrame.lift γ x = a ∧ FreeFrame.lift γ y = b
    IsPresentedBy (R ⊔ S) (n.restrict ∘ γ) := by
  intro n
  have h : Validates (R ⊔ S) (n.restrict ∘ γ) := fun x y hxy => by
    rw [FreeFrame.lift_comp, FreeFrame.lift_comp]
    rcases hxy with hxy | hxy
    · exact OrderHomClass.mono n.restrict (hγ.1 x y hxy)
    · exact (n.giRestrict.gc _ _).2 (le_relNucleus ⟨x, y, hxy, rfl, rfl⟩)
  obtain ⟨f, hf, -⟩ := hγ.existsUnique_lift (Fr.of (R ⊔ S)) fun x y hxy =>
    Fr.validates_of x y (.inl hxy)
  have hf' : f ∘ γ = Fr.of (R ⊔ S) := funext hf
  have hS (a b : A) (hab : ∃ x y, S x y ∧ FreeFrame.lift γ x = a ∧ FreeFrame.lift γ y = b) :
      f a ≤ f b := by
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hab
    rw [← FreeFrame.lift_comp, ← FreeFrame.lift_comp, hf']
    exact Fr.validates_of x y (.inr hxy)
  have hle : ImageLE n.restrict f := (imageLE_iff_kerNucleus_le (restrict_surjective n)).2 <| by
    rw [kerNucleus_restrict]
    exact sInf_le fun a b hab => le_kerNucleus_iff.2 (hS a b hab)
  obtain ⟨k, hk⟩ := hle
  have h1 (g) : k (n.restrict (γ g)) = Fr.of (R ⊔ S) g := (DFunLike.congr_fun hk (γ g)).trans (hf g)
  refine .of_inverse h k h1 fun a => ?_
  obtain ⟨a, rfl⟩ := restrict_surjective n a
  obtain ⟨x, rfl⟩ := hγ.exists_lift_eq a
  rw [← FreeFrame.lift_comp, ← FreeFrame.lift_comp, ← FreeFrame.lift_comp]
  exact congrArg (FreeFrame.lift · x) (funext fun g => (congrArg _ (h1 g)).trans (Fr.lift_of _ h g))

end Relations

section Representations

/-- Exercise 5. `o(U)` as a homomorphic image of `A`: the map `a ↦ a ⊓ U` onto the elements below
`U`. -/
theorem kerNucleus_infHom : kerNucleus (infHom U) = openNucleus U :=
  Nucleus.ext fun a => eq_of_forall_le_iff fun b => by
    rw [le_kerNucleus_iff, le_openNucleus_iff]
    exact le_inf_iff.trans (and_iff_left inf_le_right)

/-- Exercise 5. `c(U)` as a homomorphic image of `A`: the map `a ↦ a ⊔ U` onto the elements above
`U`. -/
theorem kerNucleus_supHom : kerNucleus (supHom U) = closedNucleus U :=
  Nucleus.ext fun a => eq_of_forall_le_iff fun b => by
    rw [le_kerNucleus_iff, le_closedNucleus_iff]
    exact sup_le_iff.trans (and_iff_left le_sup_right)

/-- Exercise 5. `o(U)` as a congruence. -/
theorem openNucleus_eq_iff : openNucleus U a = openNucleus U b ↔ a ⊓ U = b ⊓ U := by
  rw [← kerNucleus_infHom, kerNucleus_eq_iff]
  exact Subtype.ext_iff

/-- Exercise 5. `c(U)` as a congruence. -/
theorem closedNucleus_eq_iff : closedNucleus U a = closedNucleus U b ↔ a ⊔ U = b ⊔ U := by
  rw [closedNucleus_apply, closedNucleus_apply, sup_comm, sup_comm U]

/-- Exercise 5. `o(U)` as a `C`-ideal is generated by the pair that says `⊤ ≤ U`. -/
theorem cIdealIso_principal_top :
    cIdealIso A (CIdeal.principal _ (⊤, toDual U)) = openNucleus U := by
  refine eq_of_forall_ge_iff fun n => ?_
  rw [← OrderIso.le_symm_apply, CIdeal.principal_le, ← relNucleus_eq_openNucleus]
  constructor
  · intro h
    refine sInf_le ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact h
  · exact fun h => (le_relNucleus (R := fun a b : A => a = ⊤ ∧ b = U) ⟨rfl, rfl⟩).trans (h U)

/-- Exercise 5. `c(U)` as a `C`-ideal is generated by the pair that says `U ≤ ⊥`. -/
theorem cIdealIso_principal_bot :
    cIdealIso A (CIdeal.principal _ (U, toDual ⊥)) = closedNucleus U := by
  refine eq_of_forall_ge_iff fun n => ?_
  rw [← OrderIso.le_symm_apply, CIdeal.principal_le, ← relNucleus_eq_closedNucleus]
  constructor
  · intro h
    refine sInf_le ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact h
  · exact fun h => (le_relNucleus (R := fun a b : A => a = U ∧ b = ⊥) ⟨rfl, rfl⟩).trans (h ⊥)

/-- Exercise 5. The elements of `o(U)` as a set of fixpoints. For `c(U)` see
`range_closedNucleus`. -/
theorem range_openNucleus : Set.range (openNucleus U) = {a | U ⇨ a = a} := range_eq_fixpoints _

/-- The open and the closed sublocale of `U` are complements of each other. -/
theorem isCompl_closedNucleus_openNucleus : IsCompl (closedNucleus U) (openNucleus U) := by
  constructor
  · refine disjoint_iff_inf_le.2 fun a => ?_
    change (U ⊔ a) ⊓ (U ⇨ a) ≤ a
    rw [inf_sup_right, inf_himp_self]
    exact sup_le inf_le_right inf_le_left
  · refine codisjoint_iff_le_sup.2 fun a => ?_
    have h1 : U ≤ (closedNucleus U ⊔ openNucleus U) a :=
      le_sup_left.trans ((le_sup_left : closedNucleus U ≤ _) a)
    have h2 := (le_sup_right : openNucleus U ≤ closedNucleus U ⊔ openNucleus U)
      ((closedNucleus U ⊔ openNucleus U) a)
    rw [Nucleus.idempotent] at h2
    exact (le_himp_iff.2 (inf_le_right.trans h1)).trans h2

end Representations

section Operations

variable {n m : Nucleus A} {B : Type v} [Frame B] {C : Type w} [Frame C]

/-- Exercise 6. Meets of nuclei are computed pointwise. -/
theorem nucleus_sInf_apply (N : Set (Nucleus A)) (a : A) : sInf N a = ⨅ n ∈ N, n a := rfl

/-- Exercise 6. Meets of congruences are intersections. -/
theorem congrIso_symm_sInf (N : Set (Nucleus A)) :
    ((congrIso A).symm (sInf N)).1 a b ↔ ∀ n ∈ N, ((congrIso A).symm n).1 a b := by
  change sInf N a = sInf N b ↔ ∀ n ∈ N, n a = n b
  refine ⟨fun h n hn => ?_, fun h => iInf_congr fun n => iInf_congr (h n)⟩
  exact Nucleus.le_iff_congr.1 (sInf_le hn) a b h

/-- Exercise 6. Meets of congruence preorders are intersections. -/
theorem le_nucleus_sInf_iff (N : Set (Nucleus A)) : a ≤ sInf N b ↔ ∀ n ∈ N, a ≤ n b := le_iInf₂_iff

/-- Exercise 6. The sublocale of a binary meet of nuclei consists of the meets of elements of the
two sublocales. -/
theorem mem_range_inf_iff : a ∈ Set.range (n ⊓ m : Nucleus A) ↔
    ∃ b ∈ Set.range n, ∃ c ∈ Set.range m, b ⊓ c = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
    refine Nucleus.mem_range.2 (le_antisymm (inf_le_inf ?_ ?_) Nucleus.le_apply)
    · exact (n.monotone inf_le_left).trans (n.idempotent b).le
    · exact (m.monotone inf_le_right).trans (m.idempotent c).le

/-- Exercise 6. The sublocale of a meet of nuclei consists of the meets of elements of the given
sublocales. -/
theorem mem_range_sInf_iff (N : Set (Nucleus A)) : a ∈ Set.range (sInf N : Nucleus A) ↔
    ∃ S : Set A, (∀ s ∈ S, ∃ n ∈ N, s ∈ Set.range n) ∧ sInf S = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(fun n : Nucleus A => n a) '' N, by rintro _ ⟨n, hn, rfl⟩; exact ⟨n, hn, a, rfl⟩,
      sInf_image⟩
  · rintro ⟨S, hS, rfl⟩
    refine Nucleus.mem_range.2 (le_antisymm (le_sInf fun s hs => ?_) Nucleus.le_apply)
    obtain ⟨n, hn, h⟩ := hS s hs
    exact ((sInf_le hn : sInf N ≤ n) _).trans
      ((n.monotone (sInf_le hs)).trans (Nucleus.mem_range.1 h).le)

/-- Exercise 6. For homomorphic images, a binary meet of nuclei is given by the pair of the two
homomorphisms. -/
theorem le_kerNucleus_inf_iff {f : FrameHom A B} {g : FrameHom A C} :
    a ≤ (kerNucleus f ⊓ kerNucleus g) b ↔ (f a, g a) ≤ (f b, g b) :=
  le_inf_iff.trans (and_congr le_kerNucleus_iff le_kerNucleus_iff)

/-- Exercise 6. The sublocale of a join of nuclei is the intersection of the sublocales. -/
theorem range_sSup (N : Set (Nucleus A)) :
    Set.range (sSup N : Nucleus A) = ⋂ n ∈ N, Set.range (n : Nucleus A) := by
  refine subset_antisymm (Set.subset_iInter₂ fun n hn => nucleus_le_iff_range_subset.1
    (le_sSup hn)) ?_
  obtain ⟨k, hk⟩ : ∃ k : Nucleus A, Set.range k = ⋂ n ∈ N, Set.range (n : Nucleus A) :=
    exists_range_nucleus_eq_iff.2 <| by
      constructor
      · exact fun X hX => Set.mem_iInter₂.2 fun n hn =>
          (exists_range_nucleus_eq_iff.1 ⟨n, rfl⟩).1 X fun x hx => Set.mem_iInter₂.1 (hX hx) n hn
      · exact fun a x hx => Set.mem_iInter₂.2 fun n hn =>
          (exists_range_nucleus_eq_iff.1 ⟨n, rfl⟩).2 a x (Set.mem_iInter₂.1 hx n hn)
  rw [← hk, ← nucleus_le_iff_range_subset]
  exact sSup_le fun n hn => nucleus_le_iff_range_subset.2
    (hk.trans_subset (Set.biInter_subset_of_mem hn))

/-- Exercise 6. In terms of relations, joins of nuclei are unions of the sets of relations. -/
theorem relNucleus_sup (R S : A → A → Prop) :
    relNucleus (R ⊔ S) = relNucleus R ⊔ relNucleus S := by
  refine le_antisymm (sInf_le ?_) (sup_le ?_ ?_)
  · rintro a b (h | h)
    · exact (le_relNucleus h).trans ((le_sup_left : relNucleus R ≤ _) b)
    · exact (le_relNucleus h).trans ((le_sup_right : relNucleus S ≤ _) b)
  · exact sInf_le fun a b h => le_relNucleus (R := R ⊔ S) (.inl h)
  · exact sInf_le fun a b h => le_relNucleus (R := R ⊔ S) (.inr h)

/-- Exercise 6. The Heyting implication of nuclei. -/
theorem nucleus_himp_apply : (n ⇨ m) a = ⨅ b ≥ a, n b ⇨ m b := rfl

/-- Exercise 6. The Heyting implication in terms of congruence preorders. -/
theorem le_nucleus_himp_iff : a ≤ (n ⇨ m) b ↔ ∀ c ≥ b, ∀ d, d ≤ n c → a ⊓ d ≤ m c := by
  rw [nucleus_himp_apply, le_iInf₂_iff]
  exact forall₂_congr fun c _ => le_himp_iff.trans
    ⟨fun h d hd => (inf_le_inf_left a hd).trans h, fun h => h _ le_rfl⟩

/-- Exercise 6. The Heyting negation of nuclei. -/
theorem nucleus_compl_apply : nᶜ a = ⨅ b ≥ a, n b ⇨ b := rfl

/-- Exercise 6. The negation of a closed nucleus is the open one, and conversely. -/
theorem compl_closedNucleus : (closedNucleus U)ᶜ = openNucleus U :=
  isCompl_closedNucleus_openNucleus.compl_eq

theorem compl_openNucleus : (openNucleus U)ᶜ = closedNucleus U :=
  isCompl_closedNucleus_openNucleus.symm.compl_eq

end Operations

end TopologyViaLogic
