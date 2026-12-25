module

public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Tactic.Abel

/-!
# Section 12.3: matrix ideals

Matrix ideals over a ring that need not be commutative (Definition 12.3.1). The book quotes
Lemma 12.3.3 from the ring theory literature. It is proved here: a matrix ideal is closed under
elementary row and column operations, hence under permutations of the rows and of the columns.
-/

@[expose] public section

open Matrix MulOpposite

universe u v w

namespace TopologyViaLogic

/-- Square matrices of all finite orders over `R`. -/
abbrev SqMat (R : Type u) : Type u := Σ n : ℕ, Matrix (Fin n) (Fin n) R

/-- `Z` is the row determinantal sum of `X` and `Y`: the three agree except in one row, where `Z`
has the sum of the rows of `X` and `Y`. -/
def IsRowSum {ι : Type v} {κ : Type w} {R : Type u} [Add R] (X Y Z : Matrix ι κ R) : Prop :=
  ∃ k, (∀ j, Z k j = X k j + Y k j) ∧ ∀ i, i ≠ k → ∀ j, X i j = Z i j ∧ Y i j = Z i j

/-- `Z` is the column determinantal sum of `X` and `Y`. -/
def IsColSum {ι : Type v} {κ : Type w} {R : Type u} [Add R] (X Y Z : Matrix ι κ R) : Prop :=
  IsRowSum Xᵀ Yᵀ Zᵀ

section Diagonal

variable {R : Type u} [Zero R]

/-- The diagonal sum of two square matrices, for arbitrary index types. -/
abbrev blockSum {ι : Type v} {κ : Type w} (X : Matrix ι ι R) (Y : Matrix κ κ R) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) R := fromBlocks X 0 0 Y

/-- The diagonal sum `X ⊕ Y` of two square matrices. -/
def dsum {n m : ℕ} (X : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  (blockSum X Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The diagonal sum as an operation on `SqMat R`. -/
def SqMat.dsum (X Y : SqMat R) : SqMat R := ⟨X.1 + Y.1, TopologyViaLogic.dsum X.2 Y.2⟩

theorem blockSum_submatrix {ι ι' κ κ' : Type*} (X : Matrix ι ι R) (Y : Matrix κ κ R)
    (e f : ι' → ι) (e' f' : κ' → κ) :
    blockSum (X.submatrix e f) (Y.submatrix e' f') =
      (blockSum X Y).submatrix (Sum.map e e') (Sum.map f f') := by
  ext (i | i) (j | j) <;> rfl

theorem isRowSum_blockSum {ι κ : Type*} {S : Type u} [AddZeroClass S] {X Y Z : Matrix ι ι S}
    (h : IsRowSum X Y Z) (W : Matrix κ κ S) :
    IsRowSum (blockSum X W) (blockSum Y W) (blockSum Z W) := by
  obtain ⟨k, hk, h⟩ := h
  refine ⟨.inl k, ?_, ?_⟩
  · rintro (j | j)
    · exact hk j
    · simp
  · rintro (i | i) hi (j | j)
    · exact h i (fun e => hi (e ▸ rfl)) j
    all_goals simp

theorem IsRowSum.submatrix {ι κ ι' κ' : Type*} {S : Type u} [Add S] {X Y Z : Matrix ι κ S}
    (h : IsRowSum X Y Z) (e : ι' ≃ ι) (f : κ' → κ) :
    IsRowSum (X.submatrix e f) (Y.submatrix e f) (Z.submatrix e f) := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨e.symm k, fun j => by simpa using hk (f j),
    fun i hi j => h (e i) (fun he => hi (by simp [← he])) (f j)⟩

end Diagonal

/-- An `n × n` matrix is non-full iff it factors through some `m < n`. -/
def IsNonFull {R : Type u} [Ring R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ m < n, ∃ (Y : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin m) (Fin n) R), X = Y * Z

/-- Definition 12.3.1: matrix ideals. -/
@[ext] structure MatrixIdeal (R : Type u) [Ring R] where
  /-- The matrices in the ideal. -/
  carrier : Set (SqMat R)
  nonFull_mem : ∀ {n : ℕ} (X : Matrix (Fin n) (Fin n) R), IsNonFull X → ⟨n, X⟩ ∈ carrier
  rowSum_mem : ∀ {n : ℕ} {X Y Z : Matrix (Fin n) (Fin n) R}, IsRowSum X Y Z →
    ⟨n, X⟩ ∈ carrier → ⟨n, Y⟩ ∈ carrier → ⟨n, Z⟩ ∈ carrier
  colSum_mem : ∀ {n : ℕ} {X Y Z : Matrix (Fin n) (Fin n) R}, IsColSum X Y Z →
    ⟨n, X⟩ ∈ carrier → ⟨n, Y⟩ ∈ carrier → ⟨n, Z⟩ ∈ carrier
  dsum_mem : ∀ {X : SqMat R}, X ∈ carrier → ∀ Y, X.dsum Y ∈ carrier
  mem_of_dsum_one : ∀ {X : SqMat R} (m : ℕ), X.dsum ⟨m, 1⟩ ∈ carrier → X ∈ carrier

namespace MatrixIdeal

variable {R : Type u} [Ring R]

instance : Membership (SqMat R) (MatrixIdeal R) := ⟨fun a X => X ∈ a.carrier⟩

@[simp] theorem mem_carrier {a : MatrixIdeal R} {X : SqMat R} : X ∈ a.carrier ↔ X ∈ a := Iff.rfl

variable (a : MatrixIdeal R)

section Transpose

theorem dsum_transpose_map {S : Type v} [Zero S] (φ : R → S) (h0 : φ 0 = 0) {n m : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin m) (Fin m) R) :
    (dsum X Y)ᵀ.map φ = dsum (Xᵀ.map φ) (Yᵀ.map φ) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [dsum, h0]

/-- The transposes of the matrices of a matrix ideal form a matrix ideal over the opposite ring. -/
def transpose : MatrixIdeal Rᵐᵒᵖ where
  carrier := {X | (⟨X.1, X.2ᵀ.map unop⟩ : SqMat R) ∈ a}
  nonFull_mem X := by
    rintro ⟨m, hm, Y, Z, rfl⟩
    refine a.nonFull_mem _ ⟨m, hm, Zᵀ.map unop, Yᵀ.map unop, ?_⟩
    ext i j
    simp [Matrix.mul_apply]
  rowSum_mem {n X Y Z} h hX hY := by
    obtain ⟨k, hk, h⟩ := h
    exact a.colSum_mem (X := Xᵀ.map unop) (Y := Yᵀ.map unop) (Z := Zᵀ.map unop)
      ⟨k, fun j => congrArg unop (hk j), fun i hi j =>
      ⟨congrArg unop (h i hi j).1, congrArg unop (h i hi j).2⟩⟩ hX hY
  colSum_mem {n X Y Z} h hX hY := by
    obtain ⟨k, hk, h⟩ := h
    exact a.rowSum_mem (X := Xᵀ.map unop) (Y := Yᵀ.map unop) (Z := Zᵀ.map unop)
      ⟨k, fun j => congrArg unop (hk j), fun i hi j =>
      ⟨congrArg unop (h i hi j).1, congrArg unop (h i hi j).2⟩⟩ hX hY
  dsum_mem {X} hX Y := by
    have := a.dsum_mem hX ⟨Y.1, Y.2ᵀ.map unop⟩
    change (⟨_, (dsum X.2 Y.2)ᵀ.map unop⟩ : SqMat R) ∈ a
    rw [dsum_transpose_map unop rfl]
    exact this
  mem_of_dsum_one {X} m h := by
    refine a.mem_of_dsum_one m ?_
    change (⟨_, (dsum X.2 1)ᵀ.map unop⟩ : SqMat R) ∈ a at h
    rw [dsum_transpose_map unop rfl, transpose_one, Matrix.map_one unop rfl rfl] at h
    exact h

end Transpose

section RowOperations

variable {a} {n : ℕ} {X : Matrix (Fin n) (Fin n) R}

/-- A matrix with a row that is a multiple of another row is not full. -/
theorem isNonFull_of_row {i j : Fin n} (hij : i ≠ j) (r : R) (h : ∀ k, X i k = r * X j k) :
    IsNonFull X := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; lia⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  refine ⟨m, m.lt_succ_self, Matrix.of (i.insertNth (Pi.single j' r) fun k => Pi.single k 1),
    X.submatrix i.succAbove id, ?_⟩
  ext k l
  rw [Matrix.mul_apply]
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  · simp [h, Pi.single_apply]
  · simp [Pi.single_apply]

/-- Adding a multiple of a row to another row. -/
theorem addRow_mem (hX : ⟨n, X⟩ ∈ a) {i j : Fin n} (hij : i ≠ j) (r : R) :
    ⟨n, X.updateRow i (X i + r • X j)⟩ ∈ a := by
  have h : IsNonFull (X.updateRow i (r • X j)) :=
    isNonFull_of_row hij r fun k => by simp [hij.symm]
  exact a.rowSum_mem ⟨i, fun j => by simp, fun k hk l => by simp [hk]⟩ hX (a.nonFull_mem _ h)

/-- Exchanging two rows, with a change of sign in one of them. -/
theorem signedSwap_mem (hX : ⟨n, X⟩ ∈ a) {i j : Fin n} (hij : i ≠ j) :
    ⟨n, (X.updateRow i (X j)).updateRow j (-X i)⟩ ∈ a := by
  have h := addRow_mem (addRow_mem (addRow_mem hX hij 1) hij.symm (-1)) hij 1
  convert h using 2
  ext k l
  rcases eq_or_ne k i with rfl | hi
  · simp only [updateRow_apply, hij, hij.symm, ite_true, ite_false, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, one_mul, neg_mul]
    abel
  · rcases eq_or_ne k j with rfl | hj
    · simp [updateRow_apply, hi]
    · simp [updateRow_apply, hi, hj]

/-- Changing the sign of a row. -/
theorem negRow_mem (hX : ⟨n, X⟩ ∈ a) (i : Fin n) : ⟨n, X.updateRow i (-X i)⟩ ∈ a := by
  refine a.mem_of_dsum_one 1 ?_
  have h := a.dsum_mem hX ⟨1, -1⟩
  have hij : Fin.castAdd 1 i ≠ Fin.natAdd n 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    lia
  have h := signedSwap_mem (signedSwap_mem h hij) hij
  change (⟨n + 1, dsum (X.updateRow i (-X i)) (1 : Matrix (Fin 1) (Fin 1) R)⟩ : SqMat R) ∈ a
  convert h using 2
  ext k l
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · have hk : Fin.castAdd 1 k ≠ Fin.natAdd n 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
      lia
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
    · rcases eq_or_ne k i with rfl | hki
      · simp [dsum, updateRow_apply, hij]
      · simp [dsum, updateRow_apply, hk, hki]
  · obtain rfl := Subsingleton.elim k 0
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [dsum, updateRow_apply, hij]

theorem swapRow_mem (hX : ⟨n, X⟩ ∈ a) (i j : Fin n) :
    ⟨n, X.submatrix (Equiv.swap i j) id⟩ ∈ a := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using hX
  · have h := negRow_mem (signedSwap_mem hX hij) j
    convert h using 2
    ext k l
    rcases eq_or_ne k i with rfl | hi
    · simp [updateRow_apply, hij]
    · rcases eq_or_ne k j with rfl | hj
      · simp [updateRow_apply]
      · simp [updateRow_apply, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem permRow_mem (hX : ⟨n, X⟩ ∈ a) (σ : Equiv.Perm (Fin n)) : ⟨n, X.submatrix σ id⟩ ∈ a := by
  induction σ using Equiv.Perm.swap_induction_on generalizing X with
  | one => simpa using hX
  | swap_mul σ i j _ ih => exact ih (swapRow_mem hX i j)

theorem perm_mem (hX : ⟨n, X⟩ ∈ a) (σ τ : Equiv.Perm (Fin n)) : ⟨n, X.submatrix σ τ⟩ ∈ a :=
  permRow_mem (a := a.transpose) (X := (X.submatrix σ id)ᵀ.map op) (permRow_mem hX σ) τ

end RowOperations

section Mem

/-- Membership of a square matrix with an arbitrary finite index type. -/
def Mem {ι : Type v} (X : Matrix ι ι R) : Prop :=
  ∃ (n : ℕ) (e f : Fin n ≃ ι), ⟨n, X.submatrix e f⟩ ∈ a

variable {a} {ι : Type v} {κ : Type w}

theorem mem_iff_submatrix {n : ℕ} {X : Matrix ι ι R} (e f : Fin n ≃ ι) :
    a.Mem X ↔ ⟨n, X.submatrix e f⟩ ∈ a := by
  refine ⟨?_, fun h => ⟨n, e, f, h⟩⟩
  rintro ⟨m, e', f', h⟩
  obtain rfl : m = n := by simpa using Fintype.card_congr (e'.trans e.symm)
  simpa [Function.comp_def] using perm_mem h (e.trans e'.symm) (f.trans f'.symm)

theorem mem_iff {X : SqMat R} : X ∈ a ↔ a.Mem X.2 :=
  (mem_iff_submatrix (Equiv.refl _) (Equiv.refl _)).symm

theorem mem_submatrix {X : Matrix ι ι R} (e f : κ ≃ ι) : a.Mem (X.submatrix e f) ↔ a.Mem X := by
  constructor
  · rintro ⟨n, e', f', h⟩
    exact ⟨n, e'.trans e, f'.trans f, h⟩
  · rintro ⟨n, e', f', h⟩
    exact ⟨n, e'.trans e.symm, f'.trans f.symm, by simpa [Function.comp_def] using h⟩

theorem mem_dsum {X Y : SqMat R} : X.dsum Y ∈ a ↔ a.Mem (blockSum X.2 Y.2) :=
  mem_iff.trans (mem_submatrix finSumFinEquiv.symm finSumFinEquiv.symm)

variable {ι₁ ι₂ ι₃ : Type*} {X : Matrix ι₁ ι₁ R} {Y : Matrix ι₂ ι₂ R} {Z : Matrix ι₃ ι₃ R}

theorem mem_blockSum_comm : a.Mem (blockSum X Y) ↔ a.Mem (blockSum Y X) := by
  rw [← mem_submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)]
  exact Iff.of_eq (congrArg _ (by ext (i | i) (j | j) <;> rfl))

theorem mem_blockSum_assoc :
    a.Mem (blockSum (blockSum X Y) Z) ↔ a.Mem (blockSum X (blockSum Y Z)) := by
  rw [← mem_submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)]
  exact Iff.of_eq (congrArg _ (by ext ((i | i) | i) ((j | j) | j) <;> rfl))

theorem mem_blockSum_right_comm :
    a.Mem (blockSum (blockSum X Y) Z) ↔ a.Mem (blockSum (blockSum X Z) Y) := by
  let e : (ι₁ ⊕ ι₂) ⊕ ι₃ ≃ (ι₁ ⊕ ι₃) ⊕ ι₂ := (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  rw [← mem_submatrix e e]
  exact Iff.of_eq (congrArg _ (by ext ((i | i) | i) ((j | j) | j) <;> rfl))

/-- The diagonal sum of a matrix with a diagonal sum of matrices given up to reindexing. -/
theorem mem_blockSum_dsum_left {U V : SqMat R} {X : Matrix ι₁ ι₁ R} :
    a.Mem (blockSum (U.dsum V).2 X) ↔ a.Mem (blockSum (blockSum U.2 V.2) X) := by
  rw [← mem_submatrix (finSumFinEquiv.symm.sumCongr (Equiv.refl _))
    (finSumFinEquiv.symm.sumCongr (Equiv.refl _))]
  exact Iff.of_eq (congrArg _ (by ext (i | i) (j | j) <;> rfl))

theorem mem_blockSum_dsum_right {U V : SqMat R} {X : Matrix ι₁ ι₁ R} :
    a.Mem (blockSum X (U.dsum V).2) ↔ a.Mem (blockSum X (blockSum U.2 V.2)) := by
  rw [mem_blockSum_comm, mem_blockSum_dsum_left, mem_blockSum_comm]

theorem dsum_comm_mem {X Y : SqMat R} : X.dsum Y ∈ a ↔ Y.dsum X ∈ a := by
  rw [mem_dsum, mem_dsum, mem_blockSum_comm]

theorem dsum_assoc_mem {X Y Z : SqMat R} :
    (X.dsum Y).dsum Z ∈ a ↔ X.dsum (Y.dsum Z) ∈ a := by
  rw [mem_dsum, mem_dsum, mem_blockSum_dsum_left, mem_blockSum_dsum_right, mem_blockSum_assoc]

theorem dsum_right_comm_mem {X Y Z : SqMat R} :
    (X.dsum Y).dsum Z ∈ a ↔ (X.dsum Z).dsum Y ∈ a := by
  rw [mem_dsum, mem_dsum, mem_blockSum_dsum_left, mem_blockSum_dsum_left, mem_blockSum_right_comm]

end Mem

section Residual

theorem dsum_transpose {n m : ℕ} (X : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin m) (Fin m) R) :
    (dsum X Y)ᵀ = dsum Xᵀ Yᵀ := by
  simp [dsum, transpose_submatrix, fromBlocks_transpose]

theorem isRowSum_dsum {n m : ℕ} {X Y Z : Matrix (Fin n) (Fin n) R} (h : IsRowSum X Y Z)
    (W : Matrix (Fin m) (Fin m) R) : IsRowSum (dsum X W) (dsum Y W) (dsum Z W) :=
  (isRowSum_blockSum h W).submatrix _ _

theorem isNonFull_dsum {n m : ℕ} {X : Matrix (Fin n) (Fin n) R} (h : IsNonFull X)
    (W : Matrix (Fin m) (Fin m) R) : IsNonFull (dsum X W) := by
  obtain ⟨k, hk, Y, Z, rfl⟩ := h
  refine ⟨k + m, by lia, (fromBlocks Y 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    (fromBlocks Z 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_⟩
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp [dsum]

/-- The matrix ideal `a/B` of the matrices `X` with `X ⊕ Y ∈ a` for all `Y ∈ B`. -/
def residual (a : MatrixIdeal R) (B : Set (SqMat R)) : MatrixIdeal R where
  carrier := {X | ∀ Y ∈ B, X.dsum Y ∈ a}
  nonFull_mem _ h Y _ := a.nonFull_mem _ (isNonFull_dsum h Y.2)
  rowSum_mem h hX hY W hW := a.rowSum_mem (isRowSum_dsum h W.2) (hX W hW) (hY W hW)
  colSum_mem {n X Y Z} h hX hY W hW := by
    refine a.colSum_mem (?_ : IsRowSum _ _ _) (hX W hW) (hY W hW)
    rw [dsum_transpose, dsum_transpose, dsum_transpose]
    exact isRowSum_dsum h _
  dsum_mem hX V Y hY := dsum_right_comm_mem.2 (a.dsum_mem (hX Y hY) V)
  mem_of_dsum_one m h Y hY := a.mem_of_dsum_one m (dsum_right_comm_mem.1 (h Y hY))

theorem mem_residual {B : Set (SqMat R)} {X : SqMat R} :
    X ∈ a.residual B ↔ ∀ Y ∈ B, X.dsum Y ∈ a := Iff.rfl

theorem mem_residual_singleton {X Y : SqMat R} : X ∈ a.residual {Y} ↔ X.dsum Y ∈ a := by
  simp [mem_residual]

/-- Lemma 12.3.3. -/
theorem dsum_swap_mem {U V W X Y : SqMat R} :
    (((U.dsum V).dsum W).dsum X).dsum Y ∈ a ↔ (((U.dsum X).dsum W).dsum V).dsum Y ∈ a := by
  rw [← mem_residual_singleton, ← mem_residual_singleton a, dsum_right_comm_mem,
    ← mem_residual_singleton, dsum_right_comm_mem, mem_residual_singleton, dsum_right_comm_mem]

end Residual

end MatrixIdeal

end TopologyViaLogic
