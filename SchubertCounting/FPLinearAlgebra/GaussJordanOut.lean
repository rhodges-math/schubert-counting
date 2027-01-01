module

public import SchubertCounting.FPLinearAlgebra.GaussJordanStr
public import SchubertCounting.FPLinearAlgebra.GaussJordanRank
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolve

/-!
# Rank, kernel basis and solutions on codes

Read off the code of the reduced echelon form `R` computed by `FieldCode.gjRunS`:
* the rank (`FieldCode.rankS`), which is `Matrix.rank` (`FieldCode.rankS_matEnc`);
* the kernel basis (`FieldCode.kerS`): an `n × n` matrix whose row `f` is the kernel vector of
  `f` when column `f` is free and `0` otherwise (`FPLinearAlgebra.kerMat`); its diagonal entry
  `f` is `1` exactly for the free columns;
* the solution of `A x = y` (`FieldCode.solveS`): a flag saying whether the system has a
  solution, followed by the code of the solution `solveVec`.

The mathematical statements in terms of the input matrix are `FPLinearAlgebra.rowsKill_kerMat`,
`FPLinearAlgebra.eq_sum_kerMat`, `FPLinearAlgebra.solves_of_free` and
`FPLinearAlgebra.not_solves_of_piv`.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming Finset

section Math

variable {K : Type*} [Field K] [DecidableEq K]

/-- Row `f` of the kernel basis: the kernel vector of `f` if column `f` is free, else `0`. -/
def kerMat (R : ℕ → ℕ → K) (n r : ℕ) (f b : ℕ) : K :=
  if pivAt R n r f = r then kerVec R n r f b else 0

variable (M : ℕ → ℕ → K) (m n : ℕ)

/-- **The rows of free columns solve the system of `M`.** -/
theorem rowsKill_kerMat {f : ℕ} (hf : f < n)
    (hfree : pivAt (gjRun m n M) n (rowStart (gjRun m n M) m n) f =
      rowStart (gjRun m n M) m n) :
    RowsKill M m n (kerMat (gjRun m n M) n (rowStart (gjRun m n M) m n) f) := by
  obtain ⟨r, pc, h⟩ := echInv_gjRun M m n
  rw [rowStart_eq h] at hfree ⊢
  have hk : kerMat (gjRun m n M) n r f = kerVec (gjRun m n M) n r f :=
    funext fun b => by simp [kerMat, hfree]
  rw [← rowsKill_gjRun M m n n, ← gjRun, hk]
  exact rowsKill_kerVec h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf, hfree⟩)

/-- **Every solution is the combination of the rows of free columns.** -/
theorem eq_sum_kerMat {x : ℕ → K} (hx : RowsKill M m n x) {b : ℕ} (hb : b < n) :
    x b = ∑ f ∈ freeCols (gjRun m n M) n (rowStart (gjRun m n M) m n),
      x f * kerMat (gjRun m n M) n (rowStart (gjRun m n M) m n) f b := by
  obtain ⟨r, pc, h⟩ := echInv_gjRun M m n
  rw [rowStart_eq h]
  rw [← rowsKill_gjRun M m n n, ← gjRun] at hx
  rw [eq_sum_kerVec h hx b hb]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [kerMat, ite_eq_left (Finset.mem_filter.mp hf).2]

/-- The diagonal of the kernel basis is `1` on free columns and `0` elsewhere. -/
theorem kerMat_self (R : ℕ → ℕ → K) (n r f : ℕ) :
    kerMat R n r f f = if pivAt R n r f = r then 1 else 0 := by
  unfold kerMat kerVec
  by_cases h : pivAt R n r f = r <;> simp [h]

variable (A : ℕ → ℕ → K) (y : ℕ → K)

/-- **The solution of a system whose last augmented column is free.** -/
theorem solves_of_free
    (hfree : pivAt (gjRun m (n + 1) (augMat A y n)) (n + 1)
      (rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1)) n =
      rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1)) :
    Solves A m n (solveVec (gjRun m (n + 1) (augMat A y n)) n
      (rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1))) y := by
  obtain ⟨r, pc, h⟩ := echInv_gjRun (augMat A y n) m (n + 1)
  rw [rowStart_eq h] at hfree ⊢
  exact solves_solveVec h hfree

/-- **No solution when the last augmented column carries a pivot.** -/
theorem not_solves_of_piv
    (hpiv : pivAt (gjRun m (n + 1) (augMat A y n)) (n + 1)
      (rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1)) n ≠
      rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1)) (x : ℕ → K) :
    ¬ Solves A m n x y := by
  obtain ⟨r, pc, h⟩ := echInv_gjRun (augMat A y n) m (n + 1)
  rw [rowStart_eq h] at hpiv
  exact not_solves h (lt_of_le_of_ne firstIdx_le hpiv) x

end Math

namespace FieldCode

variable (F : FieldCode)

/-- The rank on codes: the pivot count of the run. -/
def rankS (z : List Bool) (m n : ℕ) (s : List Bool) : ℕ :=
  F.rowStartS z (F.gjRunS z m n s) m n n

/-- `leadCol` on codes. -/
def leadColS (z R : List Bool) (n k : ℕ) : ℕ :=
  firstIdx (fun b => F.isZero z (F.ent z R n k b) = false) n

/-- `pivAt` on codes. -/
def pivAtS (z R : List Bool) (n r b : ℕ) : ℕ := firstIdx (fun k => F.leadColS z R n k = b) r

/-- Entry `(f, b)` of the kernel basis, on the code `R` of a reduced echelon form. -/
def kerEntS (z R : List Bool) (n r f b : ℕ) : List Bool :=
  if F.pivAtS z R n r f = r then
    (if b = f then F.one z else if F.pivAtS z R n r b < r then
      F.sub z (F.zero z) (F.ent z R n (F.pivAtS z R n r b) f) else F.zero z)
  else F.zero z

/-- **The kernel basis on codes**, as an `n × n` matrix. -/
def kerS (z : List Bool) (m n : ℕ) (s : List Bool) : List Bool :=
  (List.range (n * n)).flatMap fun t =>
    fitTo (F.w z) (F.kerEntS z (F.gjRunS z m n s) n (F.rankS z m n s) (t / n) (t % n))

variable {F} {z : List Bool}

/-- **The rank on codes is the rank.** -/
theorem rankS_matEnc (M : ℕ → ℕ → F.K z) (m n : ℕ) :
    F.rankS z m n (F.matEnc z M m n) = (toMat M m n).rank := by
  rw [rankS, gjRunS_matEnc, rowStartS_matEnc le_rfl, rank_toMat_eq]

/-- `leadCol` on codes. -/
theorem leadColS_matEnc {R : ℕ → ℕ → F.K z} {m n k : ℕ} (hk : k < m) :
    F.leadColS z (F.matEnc z R m n) n k = leadCol R n k :=
  firstIdx_congr fun b hb => by
    rw [ent_matEnc hk hb, F.isZero_enc, decide_eq_false_iff_not]

/-- `pivAt` on codes. -/
theorem pivAtS_matEnc {R : ℕ → ℕ → F.K z} {m n r b : ℕ} (hr : r ≤ m) :
    F.pivAtS z (F.matEnc z R m n) n r b = pivAt R n r b :=
  firstIdx_congr fun k hk => by rw [leadColS_matEnc (by omega)]

/-- **The kernel basis on codes** is the code of `kerMat` of the run. -/
theorem kerS_matEnc (M : ℕ → ℕ → F.K z) (m n : ℕ) :
    F.kerS z m n (F.matEnc z M m n) =
      F.matEnc z (kerMat (gjRun m n M) n (rowStart (gjRun m n M) m n)) n n := by
  have hr : rowStart (gjRun m n M) m n ≤ m := firstIdx_le
  unfold kerS
  rw [rankS, gjRunS_matEnc, rowStartS_matEnc le_rfl]
  conv_rhs => rw [matEnc]
  refine List.flatMap_congr fun t ht => ?_
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have := List.mem_range.mp ht; rw [h0] at this; omega
    · exact h0
  have hf : t / n < n := (Nat.div_lt_iff_lt_mul hn).mpr (List.mem_range.mp ht)
  have hb : t % n < n := Nat.mod_lt _ hn
  unfold kerEntS kerMat kerVec
  simp only [pivAtS_matEnc hr]
  split_ifs with h1 h2 h3
  · rw [F.one_eq, fitTo_of_length (F.length_enc _ _)]
  · rw [ent_matEnc (by omega) hf, F.zero_eq, F.sub_enc, zero_sub,
      fitTo_of_length (F.length_enc _ _)]
  · rw [F.zero_eq, fitTo_of_length (F.length_enc _ _)]
  · rw [F.zero_eq, fitTo_of_length (F.length_enc _ _)]

end FieldCode

end FPLinearAlgebra
