module

public import SchubertCounting.FPLinearAlgebra.GaussJordanKernel

/-!
# Solving linear systems by Gauss–Jordan elimination

The system `∑_{b < n} A a b x_b = y_a` (`a < m`) is solved by running the elimination on the
augmented matrix `[A | y]` (`FPLinearAlgebra.augMat`) with `n + 1` columns. The system has a
solution exactly when the last column carries no pivot; then the solution with free coordinates
`0` has the last-column entries of the pivot rows at the pivot coordinates
(`FPLinearAlgebra.solveVec`).

## Main definitions

* `FPLinearAlgebra.Solves A m n x y`, `FPLinearAlgebra.augMat`, `FPLinearAlgebra.solveVec`.

## Main results

* `FPLinearAlgebra.solves_solveVec`: if the last column is free, `solveVec` is a solution.
* `FPLinearAlgebra.not_solves`: otherwise there is no solution.
-/

@[expose] public section

namespace FPLinearAlgebra

open LinearProgramming Finset

variable {K : Type*} [Field K]

/-- `x` solves the system `A x = y` on the rectangle `m × n`. -/
def Solves (A : ℕ → ℕ → K) (m n : ℕ) (x y : ℕ → K) : Prop :=
  ∀ a < m, ∑ b ∈ range n, A a b * x b = y a

/-- The augmented matrix `[A | y]`. -/
def augMat (A : ℕ → ℕ → K) (y : ℕ → K) (n : ℕ) : ℕ → ℕ → K :=
  fun a b => if b < n then A a b else y a

/-- A vector extended by `-1` in coordinate `n`. -/
def extVec (x : ℕ → K) (n : ℕ) : ℕ → K := fun b => if b < n then x b else -1

/-- `A x = y` exactly when `[A | y]` kills `(x, -1)`. -/
theorem solves_iff_rowsKill (A : ℕ → ℕ → K) (m n : ℕ) (x y : ℕ → K) :
    Solves A m n x y ↔ RowsKill (augMat A y n) m (n + 1) (extVec x n) := by
  have hrow : ∀ a, ∑ b ∈ range (n + 1), augMat A y n a b * extVec x n b =
      ∑ b ∈ range n, A a b * x b - y a := by
    intro a
    rw [Finset.sum_range_succ]
    simp only [augMat, extVec, lt_irrefl, ite_false]
    rw [Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_left (Finset.mem_range.mp hb), ite_eq_left (Finset.mem_range.mp hb)]]
    ring
  simp only [Solves, RowsKill, hrow, sub_eq_zero]

variable [DecidableEq K]

/-- The solution read off a reduced echelon form of `[A | y]` with `r` pivots. -/
def solveVec (R : ℕ → ℕ → K) (n r : ℕ) (b : ℕ) : K :=
  if pivAt R (n + 1) r b < r then R (pivAt R (n + 1) r b) n else 0

variable {A : ℕ → ℕ → K} {y : ℕ → K} {m n : ℕ}

/-- **If the last column is free, `solveVec` solves the system.** -/
theorem solves_solveVec {r : ℕ} {pc : ℕ → ℕ}
    (h : EchInv (gjRun m (n + 1) (augMat A y n)) m (n + 1) r pc)
    (hfree : pivAt (gjRun m (n + 1) (augMat A y n)) (n + 1) r n = r) :
    Solves A m n (solveVec (gjRun m (n + 1) (augMat A y n)) n r) y := by
  set R := gjRun m (n + 1) (augMat A y n) with hR
  rw [solves_iff_rowsKill, ← rowsKill_gjRun (augMat A y n) m (n + 1) (n + 1), ← gjRun, ← hR,
    rowsKill_iff h]
  intro k hk
  have hpk : pc k < n := by
    have h1 := h.pc_lt k hk
    have h2 : pc k ≠ n := (pivAt_eq_iff h n).mp hfree k hk
    omega
  have hnf : n ∈ freeCols R (n + 1) r :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), hfree⟩
  rw [Finset.sum_eq_single n]
  · simp only [extVec, ite_eq_left hpk, lt_irrefl, ite_false, solveVec, pivAt_pc h hk,
      ite_eq_left hk]
    ring
  · intro b hb hbn
    have hbr := (Finset.mem_filter.mp hb).2
    have hbl : b < n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
    simp only [extVec, ite_eq_left hbl, solveVec, hbr, lt_irrefl, ite_false, mul_zero]
  · intro hn; exact absurd hnf hn

/-- **If the last column carries a pivot, the system has no solution.** -/
theorem not_solves {r : ℕ} {pc : ℕ → ℕ}
    (h : EchInv (gjRun m (n + 1) (augMat A y n)) m (n + 1) r pc)
    (hpiv : pivAt (gjRun m (n + 1) (augMat A y n)) (n + 1) r n < r) (x : ℕ → K) :
    ¬ Solves A m n x y := by
  set R := gjRun m (n + 1) (augMat A y n) with hR
  intro hx
  rw [solves_iff_rowsKill, ← rowsKill_gjRun (augMat A y n) m (n + 1) (n + 1), ← gjRun, ← hR,
    rowsKill_iff h] at hx
  set k := pivAt R (n + 1) r n
  have hpk : pc k = n := pc_pivAt h hpiv
  have := hx k hpiv
  rw [hpk, Finset.sum_eq_zero] at this
  · simp only [extVec, lt_irrefl, ite_false, neg_zero] at this
    exact one_ne_zero (neg_eq_zero.mp this)
  · intro b hb
    have hbr := (Finset.mem_filter.mp hb).2
    have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hbn : b ≠ n := by
      intro he; rw [he] at hbr; omega
    rw [h.lead k hpiv b (by omega), zero_mul]

end FPLinearAlgebra
