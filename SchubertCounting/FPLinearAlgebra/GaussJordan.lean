module

public import SchubertCounting.LinearProgramming.Vectors.Search
public import Mathlib.Algebra.BigOperators.Field

/-!
# Gauss–Jordan elimination over a field

Matrices are functions `M : ℕ → ℕ → K` read on the rectangle `m × n`. Column `c` is processed
in one step (`FPLinearAlgebra.gjCol`): the rows that are zero in all columns before `c` start
at `r = rowStart M m c`; if some such row `i` has `M i c ≠ 0` (the first one,
`FPLinearAlgebra.pivRow`), rows `r` and `i` are exchanged, the new row `r` is divided by the
pivot and its multiples are subtracted from all other rows (`FPLinearAlgebra.gjStep`, written
entry by entry). The run (`FPLinearAlgebra.gjRun`) processes the columns `0, …, n - 1`.

Each step keeps the solutions of the homogeneous system (`FPLinearAlgebra.rowsKill_gjStep`):
every new row is a combination of old rows and conversely. The run therefore has the same
kernel as the input (`FPLinearAlgebra.rowsKill_gjRun`).

## Main definitions

* `FPLinearAlgebra.gjStep M r i c`: exchange rows `r`, `i`, normalize and clear column `c`.
* `FPLinearAlgebra.rowStart`, `FPLinearAlgebra.pivRow`, `FPLinearAlgebra.gjCol`,
  `FPLinearAlgebra.gjRun`.
* `FPLinearAlgebra.RowsKill M m n x`: `x` solves the homogeneous system of `M`.

## Main results

* `FPLinearAlgebra.rowsKill_gjRun`: the run has the kernel of its input.
-/

@[expose] public section

namespace FPLinearAlgebra

open LinearProgramming Finset

/-- The exchange of `r` and `i`, as a map on indices. -/
def swapIdx (r i a : ℕ) : ℕ := if a = r then i else if a = i then r else a

/-- The exchange is an involution. -/
theorem swapIdx_swapIdx (r i a : ℕ) : swapIdx r i (swapIdx r i a) = a := by
  unfold swapIdx
  split_ifs <;> omega

/-- The exchange of two indices below `m` maps indices below `m` to indices below `m`. -/
theorem swapIdx_lt {r i a m : ℕ} (hr : r < m) (hi : i < m) (ha : a < m) : swapIdx r i a < m := by
  unfold swapIdx
  split_ifs <;> omega

/-- The exchange fixes every index other than `r` and `i`. -/
theorem swapIdx_of_ne {r i a : ℕ} (hr : a ≠ r) (hi : a ≠ i) : swapIdx r i a = a := by
  simp [swapIdx, hr, hi]

section Field

variable {K : Type*} [Field K]

/-- **One elimination step** at the pivot `M i c`: rows `r` and `i` exchanged, the new row `r`
divided by the pivot, and the multiple of it that clears column `c` subtracted from every other
row. -/
def gjStep (M : ℕ → ℕ → K) (r i c : ℕ) : ℕ → ℕ → K := fun a b =>
  if a = r then M i b / M i c
  else M (swapIdx r i a) b - M (swapIdx r i a) c * (M i b / M i c)

/-- The homogeneous system of the rectangle `m × n` of `M` holds at `x`. -/
def RowsKill (M : ℕ → ℕ → K) (m n : ℕ) (x : ℕ → K) : Prop :=
  ∀ a < m, ∑ b ∈ range n, M a b * x b = 0

/-- The row sums after one step, in terms of the old row sums. -/
theorem rowSum_gjStep (M : ℕ → ℕ → K) (r i c n a : ℕ) (x : ℕ → K) :
    ∑ b ∈ range n, gjStep M r i c a b * x b =
      if a = r then (∑ b ∈ range n, M i b * x b) / M i c
      else ∑ b ∈ range n, M (swapIdx r i a) b * x b -
        M (swapIdx r i a) c * ((∑ b ∈ range n, M i b * x b) / M i c) := by
  unfold gjStep
  split_ifs with h
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  · rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- **One step keeps the kernel.** -/
theorem rowsKill_gjStep {M : ℕ → ℕ → K} {m n r i c : ℕ} (hr : r < m) (hi : i < m)
    (hp : M i c ≠ 0) (x : ℕ → K) : RowsKill (gjStep M r i c) m n x ↔ RowsKill M m n x := by
  constructor
  · intro h a ha
    have hi0 : ∑ b ∈ range n, M i b * x b = 0 := by
      have := h r hr
      rw [rowSum_gjStep, ite_eq_left rfl, div_eq_zero_iff] at this
      exact this.resolve_right hp
    by_cases hai : a = i
    · rw [hai]; exact hi0
    · have hsa := h (swapIdx r i a) (swapIdx_lt hr hi ha)
      rw [rowSum_gjStep, swapIdx_swapIdx, hi0, zero_div, mul_zero, sub_zero] at hsa
      by_cases hs : swapIdx r i a = r
      · exfalso
        have := congrArg (swapIdx r i) hs
        rw [swapIdx_swapIdx] at this
        unfold swapIdx at this
        simp only [ite_true] at this
        exact hai this
      · rw [ite_eq_right hs] at hsa
        exact hsa
  · intro h a ha
    rw [rowSum_gjStep, h i hi, zero_div, mul_zero, sub_zero]
    split_ifs
    · rfl
    · exact h _ (swapIdx_lt hr hi ha)

variable [DecidableEq K]

/-- The first row that vanishes on the columns before `c`. -/
def rowStart (M : ℕ → ℕ → K) (m c : ℕ) : ℕ := firstIdx (fun a => ∀ b < c, M a b = 0) m

/-- The first row from `rowStart` on with a nonzero entry in column `c`, or `m`. -/
def pivRow (M : ℕ → ℕ → K) (m c : ℕ) : ℕ :=
  firstIdx (fun i => rowStart M m c ≤ i ∧ M i c ≠ 0) m

/-- **Processing column `c`**: one elimination step at the pivot if there is one. -/
def gjCol (m c : ℕ) (M : ℕ → ℕ → K) : ℕ → ℕ → K :=
  if pivRow M m c < m then gjStep M (rowStart M m c) (pivRow M m c) c else M

/-- **The Gauss–Jordan run** over the columns `0, …, n - 1`. -/
def gjRun (m n : ℕ) (M : ℕ → ℕ → K) : ℕ → ℕ → K := loopN (gjCol m) n M

/-- The pivot row found is at or after `rowStart` and has a nonzero entry in column `c`. -/
theorem pivRow_spec {M : ℕ → ℕ → K} {m c : ℕ} (h : pivRow M m c < m) :
    rowStart M m c ≤ pivRow M m c ∧ M (pivRow M m c) c ≠ 0 :=
  firstIdx_spec (p := fun i => rowStart M m c ≤ i ∧ M i c ≠ 0) h

/-- Processing a column keeps the kernel. -/
theorem rowsKill_gjCol (M : ℕ → ℕ → K) (m n c : ℕ) (x : ℕ → K) :
    RowsKill (gjCol m c M) m n x ↔ RowsKill M m n x := by
  unfold gjCol
  split_ifs with h
  · exact rowsKill_gjStep (lt_of_le_of_lt (pivRow_spec h).1 h) h (pivRow_spec h).2 x
  · exact Iff.rfl

/-- **The run keeps the kernel.** -/
theorem rowsKill_gjRun (M : ℕ → ℕ → K) (m n k : ℕ) (x : ℕ → K) :
    RowsKill (loopN (gjCol m) k M) m n x ↔ RowsKill M m n x := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => rw [loopN_succ, rowsKill_gjCol, ih]

end Field

end FPLinearAlgebra
