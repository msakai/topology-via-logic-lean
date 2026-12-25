module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TopologyViaLogic.Chapter12.FieldSpectrum

/-!
# Section 12.3: singular matrices over a field

A homomorphism from `R` to a field (not necessarily commutative) gives a prime matrix ideal: the
square matrices over `R` that become singular. Cohn's theorem, that every prime matrix ideal arises
in this way, is only quoted in the book and is not proved here.
-/

@[expose] public section

open Matrix MulOpposite

universe u v

namespace TopologyViaLogic

section Units

variable {S : Type v} [Ring S]

theorem isUnit_dsum_iff {n m : ℕ} {X : Matrix (Fin n) (Fin n) S} {Y : Matrix (Fin m) (Fin m) S} :
    IsUnit (dsum X Y) ↔ IsUnit X ∧ IsUnit Y := by
  constructor
  · intro h
    obtain ⟨N, hN, hN'⟩ : ∃ N, blockSum X Y * N = 1 ∧ N * blockSum X Y = 1 := by
      obtain ⟨N, h1, h2⟩ := isUnit_iff_exists.1 h
      have hX : blockSum X Y = (dsum X Y).submatrix finSumFinEquiv finSumFinEquiv := by simp [dsum]
      exact ⟨N.submatrix finSumFinEquiv finSumFinEquiv,
        by rw [hX, submatrix_mul_equiv, h1, submatrix_one_equiv],
        by rw [hX, submatrix_mul_equiv, h2, submatrix_one_equiv]⟩
    rw [← N.fromBlocks_toBlocks, blockSum, fromBlocks_multiply, ← fromBlocks_one,
      fromBlocks_inj] at hN hN'
    exact ⟨isUnit_iff_exists.2 ⟨N.toBlocks₁₁, by simpa using hN.1, by simpa using hN'.1⟩,
      isUnit_iff_exists.2 ⟨N.toBlocks₂₂, by simpa using hN.2.2.2, by simpa using hN'.2.2.2⟩⟩
  · rintro ⟨hX, hY⟩
    obtain ⟨X', hX, hX'⟩ := isUnit_iff_exists.1 hX
    obtain ⟨Y', hY, hY'⟩ := isUnit_iff_exists.1 hY
    refine isUnit_iff_exists.2 ⟨dsum X' Y', ?_, ?_⟩ <;>
      simp [dsum, submatrix_mul_equiv, fromBlocks_multiply, hX, hX', hY, hY']

theorem transpose_op_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι S) :
    (X * Y)ᵀ.map op = Yᵀ.map op * Xᵀ.map op := by
  ext i j
  simp [Matrix.mul_apply, Finset.op_sum]

theorem isUnit_transpose_op_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι S} :
    IsUnit (Xᵀ.map op) ↔ IsUnit X := by
  have h1 : (1 : Matrix ι ι S)ᵀ.map op = 1 := by simp
  have hinj {X Y : Matrix ι ι S} (h : Xᵀ.map op = Yᵀ.map op) : X = Y := by
    ext i j
    exact op_injective (congrFun₂ h j i)
  constructor
  · intro h
    obtain ⟨N, h2, h3⟩ := isUnit_iff_exists.1 h
    obtain ⟨N, rfl⟩ : ∃ N' : Matrix ι ι S, N = N'ᵀ.map op := ⟨Nᵀ.map unop, by ext; rfl⟩
    rw [← transpose_op_mul, ← h1] at h2 h3
    exact isUnit_iff_exists.2 ⟨N, hinj h3, hinj h2⟩
  · intro h
    obtain ⟨N, h2, h3⟩ := isUnit_iff_exists.1 h
    exact isUnit_iff_exists.2 ⟨Nᵀ.map op, by rw [← transpose_op_mul, h3, h1],
      by rw [← transpose_op_mul, h2, h1]⟩

end Units

section DivisionRing

variable {K : Type v} [DivisionRing K]

theorem IsNonFull.not_isUnit {n : ℕ} {X : Matrix (Fin n) (Fin n) K} (h : IsNonFull X) :
    ¬ IsUnit X := by
  obtain ⟨m, hm, Y, Z, rfl⟩ := h
  intro hU
  have hinj : Function.Injective (Matrix.vecMulLinear Y) := fun v w hvw => by
    refine Matrix.vecMul_injective_of_isUnit hU ?_
    change v ᵥ* (Y * Z) = w ᵥ* (Y * Z)
    rw [← vecMul_vecMul, ← vecMul_vecMul]
    exact congrArg (· ᵥ* Z) hvw
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp at this
  lia

theorem IsRowSum.isUnit {n : ℕ} {X Y Z : Matrix (Fin n) (Fin n) K} (h : IsRowSum X Y Z)
    (hZ : IsUnit Z) : IsUnit X ∨ IsUnit Y := by
  obtain ⟨k, hk, h⟩ := h
  simp only [← linearIndependent_row_iff_isUnit] at *
  have key (W : Matrix (Fin n) (Fin n) K) (hW : ∀ i, i ≠ k → W i = Z i) :
      LinearIndependent K W.row ↔ W k ∉ Submodule.span K (Z.row '' {k}ᶜ) := by
    have hrow : Set.EqOn W.row Z.row {k}ᶜ := fun i hi => hW i hi
    rw [← linearIndepOn_univ_iff, show Set.univ = insert k {k}ᶜ by ext i; simp [em],
      linearIndepOn_insert (by simp), linearIndepOn_congr hrow, hrow.image_eq]
    exact and_iff_right (hZ.linearIndepOn _)
  by_contra! hne
  rw [key X fun i hi => funext fun j => (h i hi j).1,
    key Y fun i hi => funext fun j => (h i hi j).2, not_not, not_not] at hne
  refine (key Z fun _ _ => rfl).1 hZ ?_
  rw [show Z k = X k + Y k from funext hk]
  exact add_mem hne.1 hne.2

end DivisionRing

variable {R : Type u} [Ring R] {K : Type v} [DivisionRing K]

theorem dsum_map {S : Type v} [Ring S] (f : R →+* S) {n m : ℕ} (X : Matrix (Fin n) (Fin n) R)
    (Y : Matrix (Fin m) (Fin m) R) : (dsum X Y).map f = dsum (X.map f) (Y.map f) := by
  rw [dsum, ← submatrix_map, blockSum, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_zero _ (map_zero f)]
  rfl

/-- The square matrices over `R` that become singular over the field `K` form a matrix ideal. -/
def singularIdeal (f : R →+* K) : MatrixIdeal R where
  carrier := {X | ¬ IsUnit (X.2.map f)}
  nonFull_mem X := by
    rintro ⟨m, hm, Y, Z, rfl⟩
    exact IsNonFull.not_isUnit ⟨m, hm, Y.map f, Z.map f, Matrix.map_mul⟩
  rowSum_mem := by
    rintro n X Y Z ⟨k, hk, h⟩ hX hY hZ
    have h : IsRowSum (X.map f) (Y.map f) (Z.map f) :=
      ⟨k, fun j => by simp [hk], fun i hi j => by simp [h i hi j]⟩
    exact (h.isUnit hZ).elim hX hY
  colSum_mem := by
    rintro n X Y Z ⟨k, hk, h⟩ hX hY hZ
    have h : IsRowSum ((X.map f)ᵀ.map op) ((Y.map f)ᵀ.map op) ((Z.map f)ᵀ.map op) := by
      refine ⟨k, fun j => ?_, fun i hi j => ?_⟩
      · have := hk j
        simp only [transpose_apply] at this
        simp [this]
      · have := h i hi j
        simp only [transpose_apply] at this
        simp [this]
    exact (h.isUnit (isUnit_transpose_op_iff.2 hZ)).elim (fun h => hX (isUnit_transpose_op_iff.1 h))
      fun h => hY (isUnit_transpose_op_iff.1 h)
  dsum_mem {X} hX Y h := by
    change IsUnit ((dsum X.2 Y.2).map f) at h
    rw [dsum_map, isUnit_dsum_iff] at h
    exact hX h.1
  mem_of_dsum_one {X} m h hX := by
    refine h ?_
    change IsUnit ((dsum X.2 1).map f)
    rw [dsum_map, isUnit_dsum_iff]
    exact ⟨hX, by simp⟩

theorem mem_singularIdeal {f : R →+* K} {X : SqMat R} :
    X ∈ singularIdeal f ↔ ¬ IsUnit (X.2.map f) := Iff.rfl

/-- The matrix ideal of a homomorphism to a field is prime. -/
theorem isPrime_singularIdeal (f : R →+* K) : (singularIdeal f).IsPrime := by
  refine ⟨fun h => h (by simp), fun X Y h => ?_⟩
  by_contra! hne
  simp only [mem_singularIdeal, not_not] at hne
  refine h ?_
  change IsUnit ((dsum X.2 Y.2).map f)
  rw [dsum_map, isUnit_dsum_iff]
  exact hne

/-- The point of the field spectrum given by a homomorphism to a field. -/
def fieldSpectrumPoint (f : R →+* K) : (TopSystem.fieldSpectrum R).pt :=
  TopSystem.fieldSpectrumPointEquiv R ⟨singularIdeal f, isPrime_singularIdeal f⟩

/-- The open given by a matrix holds at this point iff the matrix becomes invertible over the
field. -/
theorem sat_fieldSpectrumPoint (f : R →+* K) (X : SqMat R) :
    (TopSystem.fieldSpectrum R).sat (fieldSpectrumPoint f)
      (FrameQuotient.mk (MatrixIdeal.span {X})) ↔ IsUnit (X.2.map f) := by
  refine (TopSystem.sat_fieldSpectrumPointEquiv _ _).trans ?_
  rw [MatrixIdeal.span_le]
  simp [mem_singularIdeal]

end TopologyViaLogic
