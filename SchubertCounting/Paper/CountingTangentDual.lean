module

public import SchubertCounting.Paper.CountingTangentChart
public import Mathlib.Algebra.DualNumber

/-!
# First-order variations over the dual numbers

First-order variations are computed over the dual numbers `R[ε]`: a block matrix over
`R[ε]` has a value (`fstMat`, `ε ↦ 0`) and a variation (`epsMat`, the `ε`-part). The value is
multiplicative and the variation satisfies the Leibniz rule (`fstMat_mul`, `epsMat_mul`).

For a chart with parameters moved in right logarithmic directions,
`q_j ↦ (1 + ε ξ_j) q_j` (`varyParams`), the variation of the product is the differential
`chartDiff w ch q ξ` (`epsMat_factorProd`), and the covector `chartPull κ` of the tensor of the
chart is its adjoint: `tr (κ dΦ(ξ)) = ∑_j tr ((dΦ* κ)_j ξ_j)` (`btr_mul_chartDiff`).
-/

@[expose] public section

namespace Counting

open Matrix DualNumber

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- A block over `R` viewed over `R[ε]`. -/
def liftBlk (M : Matrix (Fin h) (Fin h) R) : Matrix (Fin h) (Fin h) (DualNumber R) :=
  M.map (algebraMap R (DualNumber R))

/-- The `ε`-part of a block over `R[ε]`. -/
def epsBlk (M : Matrix (Fin h) (Fin h) (DualNumber R)) : Matrix (Fin h) (Fin h) R :=
  M.map TrivSqZeroExt.snd

/-- The value `ε ↦ 0` of a block over `R[ε]`. -/
def fstBlk (M : Matrix (Fin h) (Fin h) (DualNumber R)) : Matrix (Fin h) (Fin h) R :=
  M.map TrivSqZeroExt.fst

/-- The value `ε ↦ 0` of a block matrix over `R[ε]`. -/
def fstMat (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  M.map fstBlk

/-- The `ε`-part of a block matrix over `R[ε]`. -/
def epsMat (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  M.map epsBlk

/-- Parameters moved in right logarithmic directions: `q_j ↦ (1 + ε ξ_j) q_j`. -/
def varyParams (q ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    ℕ → Matrix (Fin h) (Fin h) (DualNumber R) :=
  fun k => (1 + (ε : DualNumber R) • liftBlk (ξ k)) * liftBlk (q k)

/-- The value of a product of blocks. -/
theorem fstBlk_mul (A B : Matrix (Fin h) (Fin h) (DualNumber R)) :
    fstBlk (A * B) = fstBlk A * fstBlk B := by
  ext x y
  simp [fstBlk, Matrix.mul_apply, TrivSqZeroExt.fst_sum]

/-- The Leibniz rule for a product of blocks. -/
theorem epsBlk_mul (A B : Matrix (Fin h) (Fin h) (DualNumber R)) :
    epsBlk (A * B) = fstBlk A * epsBlk B + epsBlk A * fstBlk B := by
  ext x y
  simp [epsBlk, fstBlk, Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]

/-- The value of a sum of blocks. -/
theorem fstBlk_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin h) (Fin h) (DualNumber R)) :
    fstBlk (∑ i ∈ s, A i) = ∑ i ∈ s, fstBlk (A i) := by
  ext x y
  simp [fstBlk, Matrix.sum_apply, TrivSqZeroExt.fst_sum]

/-- The variation of a sum of blocks. -/
theorem epsBlk_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin h) (Fin h) (DualNumber R)) :
    epsBlk (∑ i ∈ s, A i) = ∑ i ∈ s, epsBlk (A i) := by
  ext x y
  simp [epsBlk, Matrix.sum_apply, TrivSqZeroExt.snd_sum]

/-- The value of a product of block matrices. -/
theorem fstMat_mul (A B : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))) :
    fstMat (A * B) = fstMat A * fstMat B := by
  ext i j : 2
  simp only [fstMat, Matrix.map_apply, Matrix.mul_apply, fstBlk_sum, fstBlk_mul]

/-- **The Leibniz rule** for a product of block matrices. -/
theorem epsMat_mul (A B : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))) :
    epsMat (A * B) = fstMat A * epsMat B + epsMat A * fstMat B := by
  ext i j : 2
  simp only [epsMat, fstMat, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, epsBlk_sum,
    epsBlk_mul, Finset.sum_add_distrib]

/-- The value of a lifted block. -/
@[simp] theorem fstBlk_liftBlk (M : Matrix (Fin h) (Fin h) R) : fstBlk (liftBlk M) = M := by
  ext x y; simp [fstBlk, liftBlk, TrivSqZeroExt.algebraMap_eq_inl]

/-- A lifted block has no variation. -/
@[simp] theorem epsBlk_liftBlk (M : Matrix (Fin h) (Fin h) R) : epsBlk (liftBlk M) = 0 := by
  ext x y; simp [epsBlk, liftBlk, TrivSqZeroExt.algebraMap_eq_inl]

/-- The value of a moved parameter. -/
theorem fstBlk_varyParams (q ξ : ℕ → Matrix (Fin h) (Fin h) R) (k : ℕ) :
    fstBlk (varyParams q ξ k) = q k := by
  ext x y
  simp [varyParams, fstBlk, liftBlk, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    TrivSqZeroExt.fst_sum, apply_ite TrivSqZeroExt.fst, TrivSqZeroExt.algebraMap_eq_inl]

/-- The variation of a moved parameter is `ξ_k q_k`. -/
theorem epsBlk_varyParams (q ξ : ℕ → Matrix (Fin h) (Fin h) R) (k : ℕ) :
    epsBlk (varyParams q ξ k) = ξ k * q k := by
  ext x y
  simp [varyParams, epsBlk, liftBlk, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    TrivSqZeroExt.snd_sum, apply_ite TrivSqZeroExt.fst,
    apply_ite TrivSqZeroExt.snd, TrivSqZeroExt.algebraMap_eq_inl]

/-- The value of the identity block. -/
@[simp] theorem fstBlk_one : fstBlk (1 : Matrix (Fin h) (Fin h) (DualNumber R)) = 1 := by
  ext x y; simp [fstBlk, Matrix.one_apply, apply_ite TrivSqZeroExt.fst]

/-- The identity block has no variation. -/
@[simp] theorem epsBlk_one : epsBlk (1 : Matrix (Fin h) (Fin h) (DualNumber R)) = 0 := by
  ext x y; simp [epsBlk, Matrix.one_apply, apply_ite TrivSqZeroExt.snd]

/-- The value of the zero block. -/
@[simp] theorem fstBlk_zero : fstBlk (0 : Matrix (Fin h) (Fin h) (DualNumber R)) = 0 := by
  ext x y; simp [fstBlk]

/-- The zero block has no variation. -/
@[simp] theorem epsBlk_zero : epsBlk (0 : Matrix (Fin h) (Fin h) (DualNumber R)) = 0 := by
  ext x y; simp [epsBlk]

/-- The value of a block permutation matrix. -/
theorem fstMat_permBlock (σ : Equiv.Perm (Fin n)) :
    fstMat (permBlock σ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))) =
      permBlock σ := by
  ext i j : 2
  simp only [fstMat, Matrix.map_apply, permBlock_apply, apply_ite fstBlk, fstBlk_one, fstBlk_zero]

/-- A block permutation matrix has no variation. -/
theorem epsMat_permBlock (σ : Equiv.Perm (Fin n)) :
    epsMat (permBlock σ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))) = 0 := by
  ext i j : 2
  simp only [epsMat, Matrix.map_apply, permBlock_apply, apply_ite epsBlk, epsBlk_one, epsBlk_zero,
    ite_self, Matrix.zero_apply]

/-- The value of a shear. -/
theorem fstMat_shear (c p : Fin n) (x : Matrix (Fin h) (Fin h) (DualNumber R)) :
    fstMat (shear c p x) = shear c p (fstBlk x) := by
  ext i j : 1
  simp only [fstMat, shear, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> ext x y <;> simp [fstBlk, Matrix.one_apply, apply_ite TrivSqZeroExt.fst]

/-- The variation of a shear `I + E_{cp}(x)` is `E_{cp}(δx)`. -/
theorem epsMat_shear (c p : Fin n) (x : Matrix (Fin h) (Fin h) (DualNumber R)) :
    epsMat (shear c p x) = single c p (epsBlk x) := by
  ext i j : 1
  simp only [epsMat, shear, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> ext x y <;> simp [epsBlk, Matrix.one_apply, apply_ite TrivSqZeroExt.snd]

/-- **The differential of the chart** in right logarithmic directions `ξ`: at the `j`th
omission the factor varies by `E_{i+1,i}(ξ_j q_j)`. -/
def chartDiff : List (Fin (n - 1)) → List Bool → (ℕ → Matrix (Fin h) (Fin h) R) →
    (ℕ → Matrix (Fin h) (Fin h) R) → Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
  | [], _, _, _ => 0
  | _ :: _, [], _, _ => 0
  | i :: w, true :: ch, q, ξ => permBlock (adjSwap i) * chartDiff w ch q ξ
  | i :: w, false :: ch, q, ξ =>
      single (letterRight i) (letterLeft i) (ξ 0 * q 0) * factorProd w ch (fun j => q (j + 1)) +
        shear (letterRight i) (letterLeft i) (q 0) *
          chartDiff w ch (fun j => q (j + 1)) (fun j => ξ (j + 1))

/-- The chart with moved parameters has the original value. -/
theorem fstMat_factorProd (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    fstMat (factorProd w ch (varyParams q ξ)) = factorProd w ch q := by
  induction w generalizing ch q ξ with
  | nil => ext i j : 2; simp [factorProd, fstMat, Matrix.one_apply, apply_ite fstBlk]
  | cons i w ih =>
    cases ch with
    | nil => ext i j : 2; simp [factorProd, fstMat, Matrix.one_apply, apply_ite fstBlk]
    | cons b ch =>
      cases b with
      | true => simp only [factorProd, fstMat_mul, fstMat_permBlock, ih]
      | false =>
        simp only [factorProd, fstMat_mul, fstMat_shear, fstBlk_varyParams]
        exact congrArg _ (ih ch (fun j => q (j + 1)) (fun j => ξ (j + 1)))

/-- **The variation of the chart** with parameters moved in the directions `ξ` is the
differential `chartDiff`. -/
theorem epsMat_factorProd (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    epsMat (factorProd w ch (varyParams q ξ)) = chartDiff w ch q ξ := by
  induction w generalizing ch q ξ with
  | nil => ext i j : 2; simp [factorProd, chartDiff, epsMat, Matrix.one_apply, apply_ite epsBlk]
  | cons i w ih =>
    cases ch with
    | nil => ext i j : 2; simp [factorProd, chartDiff, epsMat, Matrix.one_apply, apply_ite epsBlk]
    | cons b ch =>
      cases b with
      | true =>
        simp only [factorProd, chartDiff, epsMat_mul, fstMat_permBlock, epsMat_permBlock, ih,
          Matrix.zero_mul, add_zero]
      | false =>
        simp only [factorProd, chartDiff, epsMat_mul, fstMat_shear, epsMat_shear,
          fstBlk_varyParams, epsBlk_varyParams]
        rw [add_comm]
        exact congrArg₂ _ (congrArg _ (fstMat_factorProd w ch _ _))
          (congrArg _ (ih ch (fun j => q (j + 1)) (fun j => ξ (j + 1))))

/-- The number of omissions along a word. -/
def omitCount : List (Fin (n - 1)) → List Bool → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | _ :: w, true :: ch => omitCount w ch
  | _ :: w, false :: ch => omitCount w ch + 1

/-- The pairing `∑_{j < m} tr (φ_j ξ_j)` of the first `m` blocks of two lists. -/
def seqPair : ℕ → (ℕ → Matrix (Fin h) (Fin h) R) → (ℕ → Matrix (Fin h) (Fin h) R) → R
  | 0, _, _ => 0
  | m + 1, φ, ξ => (φ 0 * ξ 0).trace + seqPair m (fun j => φ (j + 1)) fun j => ξ (j + 1)

/-- `seqPair` is the finite sum of the traces. -/
theorem seqPair_eq_sum (m : ℕ) (φ ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    seqPair m φ ξ = ∑ j ∈ Finset.range m, (φ j * ξ j).trace := by
  induction m generalizing φ ξ with
  | zero => rfl
  | succ m ih => rw [seqPair, ih, Finset.sum_range_succ', add_comm]

/-- **`chartPull` is the adjoint of the differential**: `tr (κ dΦ(ξ)) = ⟨dΦ* κ, ξ⟩`. -/
theorem btr_mul_chartDiff (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ : ℕ → Matrix (Fin h) (Fin h) R) (κ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (κ * chartDiff w ch q ξ) = seqPair (omitCount w ch) (chartPull w ch q κ) ξ := by
  induction w generalizing ch q ξ κ with
  | nil => simp [chartDiff, omitCount, seqPair, btr_zero]
  | cons i w ih =>
    cases ch with
    | nil => simp [chartDiff, omitCount, seqPair, btr_zero]
    | cons b ch =>
      cases b with
      | true =>
        simp only [chartDiff, omitCount, chartPull]
        rw [← Matrix.mul_assoc, ih]
      | false =>
        simp only [chartDiff, omitCount, chartPull, seqPair, consSeq_zero, consSeq_succ_fun]
        rw [Matrix.mul_add, btr_add, ← Matrix.mul_assoc κ (shear _ _ _), ih,
          ← Matrix.mul_assoc, btr_mul_comm, ← Matrix.mul_assoc, btr_mul_single,
          ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

end Counting
