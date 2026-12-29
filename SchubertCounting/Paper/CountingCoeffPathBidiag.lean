import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Paths in an upper bidiagonal inverse

Repeating an invertible block on the diagonal and adding new blocks on successive upper edges
gives inverse blocks that are ordered products along the intervening path. The formula holds
over an arbitrary ring, so it applies to block matrices over a division ring and Laurent series.
-/

namespace Counting

open Matrix

variable {R : Type*} [Ring R]

/-- The ordered product of `k` edges starting at vertex `i`. -/
def pathProduct (B : ℕ → R) (i : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 => pathProduct B i k * B (i + k)

/-- A strictly upper bidiagonal matrix. -/
def bidiagEdges (d : ℕ) (B : ℕ → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => if j.val = i.val + 1 then B i.val else 0

/-- Powers of the edge matrix follow successive upper edges. -/
theorem bidiagEdges_pow (d : ℕ) (B : ℕ → R) (k : ℕ) (i j : Fin d) :
    (bidiagEdges d B ^ k) i j =
      if j.val = i.val + k then pathProduct B i.val k else 0 := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm, pathProduct]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.val + k < d
    · let p : Fin d := ⟨i.val + k, h⟩
      rw [Finset.sum_eq_single p]
      · rw [ih, ite_eq_left rfl]
        simp [bidiagEdges, p, Nat.add_assoc, pathProduct]
      · intro a _ ha
        rw [ih, ite_eq_right (fun he => ha (Fin.ext he)), zero_mul]
      · simp
    · rw [ite_eq_right (by have hj := j.isLt; omega)]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ih, ite_eq_right (by have ha := a.isLt; omega), zero_mul]

/-- An upper bidiagonal matrix with diagonal `A` and off-diagonal `-B`. -/
def bidiagMatrix (d : ℕ) (A : R) (B : ℕ → R) : Matrix (Fin d) (Fin d) R :=
  diagonal (fun _ => A) - bidiagEdges d B

/-- The finite geometric formula for the bidiagonal inverse. -/
def bidiagInverse (d : ℕ) (A : Rˣ) (B : ℕ → R) : Matrix (Fin d) (Fin d) R :=
  (∑ k ∈ Finset.range d, bidiagEdges d (fun j => (↑A⁻¹ : R) * B j) ^ k) *
    diagonal (fun _ => (↑A⁻¹ : R))

private theorem bidiagMatrix_factor (d : ℕ) (A : Rˣ) (B : ℕ → R) :
    bidiagMatrix d (A : R) B = diagonal (fun _ => (A : R)) *
      (1 - bidiagEdges d (fun j => (↑A⁻¹ : R) * B j)) := by
  unfold bidiagMatrix
  rw [Matrix.mul_sub, Matrix.mul_one]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [Matrix.diagonal_mul]
  by_cases h : j.val = i.val + 1 <;> simp [bidiagEdges, h, ← mul_assoc]

/-- The bidiagonal geometric formula gives both inverse identities. -/
theorem bidiagInverse_mul (d : ℕ) (A : Rˣ) (B : ℕ → R) :
    bidiagInverse d A B * bidiagMatrix d (A : R) B = 1 ∧
      bidiagMatrix d (A : R) B * bidiagInverse d A B = 1 := by
  let X := bidiagEdges d fun j => (↑A⁻¹ : R) * B j
  let S := ∑ k ∈ Finset.range d, X ^ k
  let D : Matrix (Fin d) (Fin d) R := diagonal fun _ => (A : R)
  let E : Matrix (Fin d) (Fin d) R := diagonal fun _ => (↑A⁻¹ : R)
  have hnil : X ^ d = 0 := by
    refine Matrix.ext fun i j => ?_
    unfold X
    rw [bidiagEdges_pow, ite_eq_right (by have hj := j.isLt; omega), Matrix.zero_apply]
  have hS : S * (1 - X) = 1 := by
    unfold S
    rw [geom_sum_mul_neg, hnil, sub_zero]
  have hX : (1 - X) * S = 1 := by
    unfold S
    rw [mul_neg_geom_sum, hnil, sub_zero]
  have hE : E * D = 1 := by
    unfold E D
    rw [Matrix.diagonal_mul_diagonal]
    simp
  have hD : D * E = 1 := by
    unfold E D
    rw [Matrix.diagonal_mul_diagonal]
    simp
  rw [bidiagMatrix_factor]
  change (S * E) * (D * (1 - X)) = 1 ∧ (D * (1 - X)) * (S * E) = 1
  constructor
  · rw [← mul_assoc, mul_assoc S E, hE, mul_one, hS]
  · rw [mul_assoc D, ← mul_assoc (1 - X), hX, one_mul, hD]

/-- Each upper inverse block is the ordered path product times the diagonal inverse. -/
theorem bidiagInverse_apply (d : ℕ) (A : Rˣ) (B : ℕ → R) (i j : Fin d) :
    bidiagInverse d A B i j =
      if i.val ≤ j.val then
        pathProduct (fun t => (↑A⁻¹ : R) * B t) i.val (j.val - i.val) * (↑A⁻¹ : R)
      else 0 := by
  rw [bidiagInverse, Matrix.mul_diagonal, Matrix.sum_apply]
  by_cases h : i.val ≤ j.val
  · rw [ite_eq_left h, Finset.sum_eq_single (j.val - i.val)]
    · rw [bidiagEdges_pow, ite_eq_left (by omega)]
    · intro k _ hk
      rw [bidiagEdges_pow, ite_eq_right (by omega)]
    · intro hbad
      exact (hbad (Finset.mem_range.mpr (by have hj := j.isLt; omega))).elim
  · rw [ite_eq_right h, Finset.sum_eq_zero, zero_mul]
    intro k _
    rw [bidiagEdges_pow, ite_eq_right (by omega)]

end Counting
