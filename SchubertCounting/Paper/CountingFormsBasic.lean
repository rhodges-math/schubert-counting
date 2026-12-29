import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Block projections and the trace pairing

Matrices in `Matrix (Fin n) (Fin n) α` are `n × n` block matrices. The subscripts `≥, >, ≤, <`
denote projection to the block upper, strictly upper, lower and strictly lower parts:
`projGe`, `projGt`, `projLe`, `projLt`. Also `projDiag` is the block diagonal and
`rzero M = M_> - M_<` is the matrix `r₀(M)`.

For blocks `Q = Mat_h(R)` over a commutative ring `R`, `btr M = ∑ i, tr (M i i)` is the trace
of the `nh × nh` matrix. A covector `η` acts on a variation `δg` by `btr (η * δg)`. It is cyclic
(`btr_mul_comm`), and the upper part of one factor pairs with the lower part of the other
(`btr_projGe_mul`, `btr_projGt_mul`).
-/

namespace Counting

open Matrix

variable {α : Type*} {n : ℕ}

section Projections

variable [Zero α]

/-- `M_≥`: the block upper part, keeping the blocks `(i, j)` with `i ≤ j`. -/
def projGe (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => if i ≤ j then M i j else 0

/-- `M_>`: the strictly block upper part, keeping the blocks `(i, j)` with `i < j`. -/
def projGt (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => if i < j then M i j else 0

/-- `M_≤`: the block lower part, keeping the blocks `(i, j)` with `j ≤ i`. -/
def projLe (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => if j ≤ i then M i j else 0

/-- `M_<`: the strictly block lower part, keeping the blocks `(i, j)` with `j < i`. -/
def projLt (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => if j < i then M i j else 0

/-- `diag M`: the block diagonal part of `M`. -/
def projDiag (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => if i = j then M i j else 0

/-- `M` is block lower triangular. -/
def IsLowerTri (M : Matrix (Fin n) (Fin n) α) : Prop := ∀ i j : Fin n, i < j → M i j = 0

/-- `M` is strictly block lower triangular. -/
def IsStrictLowerTri (M : Matrix (Fin n) (Fin n) α) : Prop := ∀ i j : Fin n, i ≤ j → M i j = 0

/-- The entries of the projection. -/
@[simp] theorem projGe_apply (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    projGe M i j = if i ≤ j then M i j else 0 := rfl

/-- The entries of the projection. -/
@[simp] theorem projGt_apply (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    projGt M i j = if i < j then M i j else 0 := rfl

/-- The entries of the projection. -/
@[simp] theorem projLe_apply (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    projLe M i j = if j ≤ i then M i j else 0 := rfl

/-- The entries of the projection. -/
@[simp] theorem projLt_apply (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    projLt M i j = if j < i then M i j else 0 := rfl

/-- The entries of the projection. -/
@[simp] theorem projDiag_apply (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    projDiag M i j = if i = j then M i j else 0 := rfl

/-- The lower part of any matrix is lower triangular. -/
theorem isLowerTri_projLe (M : Matrix (Fin n) (Fin n) α) : IsLowerTri (projLe M) :=
  fun i j h => by simp [not_le.mpr h]

/-- The strictly lower part of any matrix is strictly lower triangular. -/
theorem isStrictLowerTri_projLt (M : Matrix (Fin n) (Fin n) α) :
    IsStrictLowerTri (projLt M) :=
  fun i j h => by simp [not_lt.mpr h]

/-- A lower triangular matrix is its own lower part. -/
theorem IsLowerTri.projLe_eq {M : Matrix (Fin n) (Fin n) α} (hM : IsLowerTri M) :
    projLe M = M := by
  ext i j
  by_cases h : j ≤ i
  · simp [h]
  · simp [h, hM i j (not_le.mp h)]

end Projections

section Additive

variable [AddCommGroup α]

/-- `M = M_≥ + M_<`. -/
theorem projGe_add_projLt (M : Matrix (Fin n) (Fin n) α) : projGe M + projLt M = M := by
  ext i j
  by_cases h : i ≤ j
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- `M = M_≤ + M_>`. -/
theorem projLe_add_projGt (M : Matrix (Fin n) (Fin n) α) : projLe M + projGt M = M := by
  ext i j
  by_cases h : j ≤ i
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- `M_≥ = diag M + M_>`. -/
theorem projGe_eq (M : Matrix (Fin n) (Fin n) α) : projGe M = projDiag M + projGt M := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

/-- `M_≤ = diag M + M_<`. -/
theorem projLe_eq (M : Matrix (Fin n) (Fin n) α) : projLe M = projDiag M + projLt M := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne]
  · simp
  · simp [h, h.le, h.ne']

/-- `r₀(M) = M_> - M_<`. -/
def rzero (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α := projGt M - projLt M

/-- `r₀(M) = M_≥ - M_≤`, since both differ from `M_> - M_<` by the diagonal. -/
theorem rzero_eq (M : Matrix (Fin n) (Fin n) α) : rzero M = projGe M - projLe M := by
  rw [rzero, projGe_eq, projLe_eq]; abel

end Additive

section Trace

variable {R : Type*} [CommRing R] {h : ℕ}

/-- The trace of an `n × n` block matrix with blocks in `Mat_h(R)`: `∑ i, tr (M i i)`. -/
def btr (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) : R := ∑ i, (M i i).trace

/-- The block trace is additive. -/
theorem btr_add (M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (M + N) = btr M + btr N := by
  simp [btr, Finset.sum_add_distrib]

/-- The block trace is additive. -/
theorem btr_sub (M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (M - N) = btr M - btr N := by
  simp [btr, Finset.sum_sub_distrib]

/-- The block trace is additive. -/
theorem btr_neg (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (-M) = -btr M := by
  simp [btr]

/-- The block trace of zero. -/
theorem btr_zero : btr (0 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) = 0 := by
  simp [btr]

/-- The block trace as a double sum over the entries of a product. -/
theorem btr_mul (M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (M * N) = ∑ i, ∑ k, (M i k * N k i).trace := by
  simp [btr, Matrix.mul_apply, Matrix.trace_sum]

/-- The block trace is cyclic: `tr (M N) = tr (N M)`. -/
theorem btr_mul_comm (M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (M * N) = btr (N * M) := by
  rw [btr_mul, btr_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Matrix.trace_mul_comm _ _

/-- The upper part of one factor pairs with the lower part of the other. -/
theorem btr_projGe_mul (M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (projGe M * N) = btr (M * projLe N) := by
  rw [btr_mul, btr_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : i ≤ k <;> simp [hik]

/-- The strictly upper part of one factor pairs with the strictly lower part of the other. -/
theorem btr_projGt_mul (M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (projGt M * N) = btr (M * projLt N) := by
  rw [btr_mul, btr_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : i < k <;> simp [hik]

end Trace

end Counting
