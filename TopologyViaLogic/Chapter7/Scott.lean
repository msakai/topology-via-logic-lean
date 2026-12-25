module

public import Mathlib.Topology.Order.ScottTopology
public import TopologyViaLogic.Chapter7.Disjunction

/-!
# Section 7.3: the Scott topology

We use Mathlib's `Topology.scott X Set.univ`, and show that its open sets are the ones described
in the book. Mathlib orders topologies so that `t ≤ t'` means that `t` is finer.
-/

@[expose] public section

open Order Topology

universe u v

namespace TopologyViaLogic

section Poset

variable {X : Type u} [Preorder X]

/-- A Scott open set: upper closed and inaccessible by directed joins. -/
structure IsScottOpen (U : Set X) : Prop where
  upper : IsUpperSet U
  inacc : ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S → ∀ x, IsLUB S x → x ∈ U →
    ∃ y ∈ S, y ∈ U

/-- Theorem 7.3.1 (i). The Scott open sets form a topology, namely Mathlib's Scott topology. -/
theorem isOpen_scott_iff {U : Set X} : IsOpen[Topology.scott X Set.univ] U ↔ IsScottOpen U := by
  let _ : TopologicalSpace X := Topology.scott X Set.univ
  have _ : Topology.IsScott X Set.univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
    dirSupInaccOn_univ]
  exact ⟨fun h => ⟨h.1, fun S hne hd x hx hU => h.2 hne hd hx hU⟩,
    fun h => ⟨h.upper, fun S hne hd x hx hU => h.inacc S hne hd x hx hU⟩⟩

/-- The set used in the proof of Theorem 7.3.1 (ii). -/
theorem isScottOpen_not_le (y : X) : IsScottOpen {z | ¬ z ≤ y} where
  upper _ _ h h' h'' := h' (h.trans h'')
  inacc S _ _ x hx hxy := by
    by_contra! H
    exact hxy (hx.2 fun z hz => not_not.1 (H z hz))

variable (X) in
/-- A preorder as a system, with the Scott topology. -/
def scottSystem : TopSystem.{u, u} := @TopSystem.ofSpace X (Topology.scott X Set.univ)

theorem scottSystem_def : scottSystem X = @TopSystem.ofSpace X (Topology.scott X Set.univ) := rfl

/-- Theorem 7.3.1 (ii). The specialization ordering of the Scott topology is the original one. -/
theorem spec_scottSystem_iff {x y : X} : (scottSystem X).Spec x y ↔ x ≤ y := by
  let _ : TopologicalSpace X := Topology.scott X Set.univ
  constructor
  · intro h
    by_contra hxy
    exact h (⟨_, isOpen_scott_iff.2 (isScottOpen_not_le y)⟩ : TopologicalSpace.Opens X) hxy
      (le_refl y)
  · exact fun h U hx => (isOpen_scott_iff.1 (TopologicalSpace.Opens.isOpen U)).upper h hx

/-- The topology `t` turns the directed joins of `X` into disjunctions. -/
def MakesJoinsDisjunctions (t : TopologicalSpace X) : Prop :=
  ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S → ∀ x, IsLUB S x →
    (@TopSystem.ofSpace X t).IsDisjunction S x

/-- Theorem 7.3.1 (iii), as an equivalence: a topology turns all directed joins into disjunctions
iff it is coarser than the Scott topology. -/
theorem makesJoinsDisjunctions_iff {t : TopologicalSpace X} :
    MakesJoinsDisjunctions t ↔ Topology.scott X Set.univ ≤ t := by
  constructor
  · refine fun h U hU => isOpen_scott_iff.2 ⟨fun x y hxy hx => ?_, fun S hne hd x hx hxU => ?_⟩
    · have hlub : IsLUB {x, y} y :=
        ⟨by rintro _ (rfl | rfl); exacts [hxy, le_rfl], fun _ hz => hz (.inr rfl)⟩
      exact (h {x, y} ⟨x, .inl rfl⟩ (directedOn_pair hxy) y hlub
        (⟨U, hU⟩ : TopologicalSpace.Opens X)).2 ⟨x, .inl rfl, hx⟩
    · exact (h S hne hd x hx (⟨U, hU⟩ : TopologicalSpace.Opens X)).1 hxU
  · intro h S hne hd x hx U
    have hU := isOpen_scott_iff.1 (h _ (TopologicalSpace.Opens.isOpen U))
    exact ⟨hU.inacc S hne hd x hx, fun ⟨y, hy, hyU⟩ => hU.upper (hx.1 hy) hyU⟩

/-- Theorem 7.3.1 (iii). The Scott topology is the finest one turning all directed joins into
disjunctions. -/
theorem isLeast_scott :
    IsLeast {t : TopologicalSpace X | MakesJoinsDisjunctions t} (Topology.scott X Set.univ) :=
  ⟨makesJoinsDisjunctions_iff.2 le_rfl, fun _ h => makesJoinsDisjunctions_iff.1 h⟩

/-- Theorem 7.3.1 (iv). A function is continuous for the Scott topologies iff it preserves
directed joins. -/
theorem continuous_scott_iff {Y : Type v} [Preorder Y] {f : X → Y} :
    @Continuous X Y (Topology.scott X Set.univ) (Topology.scott Y Set.univ) f ↔
      ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S → ∀ x, IsLUB S x → IsLUB (f '' S) (f x) := by
  let _ : TopologicalSpace X := Topology.scott X Set.univ
  let _ : TopologicalSpace Y := Topology.scott Y Set.univ
  have _ : Topology.IsScott X Set.univ := ⟨rfl⟩
  have _ : Topology.IsScott Y Set.univ := ⟨rfl⟩
  rw [← Topology.IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ)
    fun _ _ _ => trivial]
  exact ⟨fun h S hne hd x hx => h trivial hne hd hx, fun h S _ hne hd x hx => h S hne hd x hx⟩

/-- Exercise 7.5. The closed sets of the Scott topology. -/
theorem isClosed_scott_iff {C : Set X} : IsClosed[Topology.scott X Set.univ] C ↔
    IsLowerSet C ∧ ∀ S ⊆ C, S.Nonempty → DirectedOn (· ≤ ·) S → ∀ x, IsLUB S x → x ∈ C := by
  rw [← @isOpen_compl_iff _ _ (Topology.scott X Set.univ), isOpen_scott_iff]
  constructor
  · refine fun h => ⟨isUpperSet_compl.1 h.upper, fun S hS hne hd x hx => ?_⟩
    by_contra hxC
    obtain ⟨y, hy, hyC⟩ := h.inacc S hne hd x hx hxC
    exact hyC (hS hy)
  · refine fun h => ⟨isUpperSet_compl.2 h.1, fun S hne hd x hx hxC => ?_⟩
    by_contra! H
    exact hxC (h.2 S (fun y hy => not_not.1 (H y hy)) hne hd x hx)

end Poset

namespace TopSystem

variable {D : TopSystem.{u, v}}

/-- Corollary 7.3.2. In a locale, the extent of any open is Scott open for the specialization
order. -/
theorem IsLocalic.isScottOpen_extent (hD : D.IsLocalic) (a : D.Ω) :
    @IsScottOpen D.pt D.specPreorder (D.extent a) :=
  @IsScottOpen.mk D.pt D.specPreorder _ (fun _ _ h hx => h a hx) fun _ hne hd _ hx hxa =>
    ((hD.isJoin_iff_isDisjunction hne hd).1 hx a).1 hxa

/-- Corollary 7.3.2, in terms of topologies: the topology of a locale is coarser than the Scott
topology. -/
theorem IsLocalic.scott_le (hD : D.IsLocalic) :
    @Topology.scott D.pt Set.univ D.specPreorder ≤ instTopologicalSpacePt D := by
  rintro _ ⟨a, rfl⟩
  exact (@isOpen_scott_iff D.pt D.specPreorder _).2 (hD.isScottOpen_extent a)

end TopSystem

section Kahn

variable {X : Type u}

/-- An infinite sequence is the directed join of its finite prefixes. -/
theorem KSeq.isLUB_prefixes (s : KSeq X) :
    IsLUB ((fun l : Word X => KSeq.fin l.list) '' {l | s.HasPrefix l}) s := by
  constructor
  · rintro _ ⟨l, hl, rfl⟩
    exact KSeq.fin_le_iff.2 hl
  · exact fun t ht => KSeq.le_iff.2 fun l hl => KSeq.fin_le_iff.1 (ht ⟨l, hl, rfl⟩)

theorem KSeq.directedOn_prefixes (s : KSeq X) :
    DirectedOn (· ≤ ·) ((fun l : Word X => KSeq.fin l.list) '' {l | s.HasPrefix l}) := by
  rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
  have mono {l m : Word X} (h : l ≤ m) : KSeq.fin l.list ≤ KSeq.fin m.list :=
    KSeq.fin_le_iff.2 (KSeq.hasPrefix_fin.2 h)
  rcases hl.le_total hm with h | h
  · exact ⟨_, ⟨m, hm, rfl⟩, mono h, le_rfl⟩
  · exact ⟨_, ⟨l, hl, rfl⟩, le_rfl, mono h⟩

/-- Example 7.3.3. The topology of the Kahn domain is the Scott topology of the prefix
ordering. -/
theorem isOpen_kahn_iff {U : Set (KSeq X)} :
    IsOpen (X := (kahn X).pt) U ↔ IsScottOpen U := by
  constructor
  · intro hU
    have e : (kahn X).specPreorder = (inferInstanceAs (Preorder (KSeq X))) :=
      Preorder.ext fun _ _ => TopSystem.spec_kahn_iff
    obtain ⟨a, rfl⟩ := hU
    have := isLocalic_kahn.isScottOpen_extent a
    rw [e] at this
    exact this
  · intro hU
    let a : KahnFrame X := ⟨{l | KSeq.fin (OrderDual.ofDual l).list ∈ U}, fun l m h hl =>
      hU.upper (KSeq.fin_le_iff.2 (KSeq.hasPrefix_fin.2 h)) hl⟩
    refine ⟨a, Set.ext fun s => ⟨fun ⟨l, hl, hs⟩ => hU.upper (KSeq.fin_le_iff.2 hs) hl,
      fun hs => ?_⟩⟩
    obtain ⟨_, ⟨l, hl, rfl⟩, hlU⟩ := hU.inacc _ (Set.Nonempty.image _ ⟨⟨[]⟩, s.hasPrefix_nil⟩)
      s.directedOn_prefixes s s.isLUB_prefixes hs
    exact ⟨l, hlU, hl⟩

end Kahn

end TopologyViaLogic
