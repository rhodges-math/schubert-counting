module

public import SchubertCounting.Paper.CountingFPOptColumnCodeEq

/-!
# Computing the independent input columns from coded rank queries

A prefix query masks the remaining input columns and computes the rank of exactly that
prefix. The first rank increases select a basis of the output column span.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming Matrix Module SkewFields SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ}
  {A : (z : List Bool) → Fin (G z) → ℤ} (O : CanonOps F G D A)

/-- The coded rank of the first `t` input columns. -/
def colPrefixRankS (z σ : List Bool) (m p q t : ℕ) : ℕ :=
  O.rankS z (pickInputSysCode F z σ (fun j => if j < t then j else q) (G z) m p q q) m p q

/-- The prefix rank query is polynomial-time in the system code. -/
theorem colPrefixRankS_unary (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q T : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hT : UnaryFn T) :
    UnaryFn fun w => colPrefixRankS O (Z w) (S w) (M w) (P w) (Q w) (T w) :=
  O.rankS_unary hG hD hZ
    (pickInputSysCode_FP hZ hS (hG.comp hZ) hM hP hQ hQ (fun hJ =>
      UnaryFn.ite (FPPred.lt hJ hT.lift) hJ hQ.lift)) hM hP hQ

/-- The query returns the rank of the output prefix itself. -/
theorem colPrefixRankS_eq {z : List Bool} {m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p)) (t : ℕ)
    (hD : widthD (G z) (m + p) ≤ D z)
    {Qi : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) (A z))}
    (h₁ : sys.square (A z) * Qi = 1) (h₂ : Qi * sys.square (A z) = 1) :
    colPrefixRankS O z (sysCode F z sys) m p q t =
      colPrefixRank (sys.outMat (A z) * Qi * sys.inMat (A z)) t := by
  let idx := fun j : ℕ => if j < t then j else q
  let V := sys.outMat (A z) * Qi * sys.inMat (A z)
  have hm : (Matrix.of fun i (j : Fin q) => (pickFinColumn idx j).elim 0 (V i)) =
      Matrix.of (fun i (j : Fin q) => if j.val < t then V i j else 0) := by
    refine Matrix.ext fun i j => ?_
    by_cases hj : j.val < t
    · simp only [Matrix.of_apply, pickFinColumn, idx, ite_eq_left hj,
        dite_eq_left j.isLt, Option.elim_some]
    · simp only [Matrix.of_apply, pickFinColumn, idx, ite_eq_right hj,
        dite_eq_right (lt_irrefl q), Option.elim_none]
  rw [colPrefixRankS, pickInputSysCode_eq,
    O.rankS_eq (pickInputSys sys (pickFinColumn idx : Fin q → _)) hD h₁ h₂,
    pickInputSys_output, hm, rightRank, range_masked_cols]
  rfl

/-- Find the column of the given rank increase. -/
def colPivotSysIdx (z σ : List Bool) (m p q j : ℕ) : ℕ :=
  rankPivotIdx (colPrefixRankS O z σ m p q) q j

/-- Each independent column index is computed in polynomial time in unary. -/
theorem colPivotSysIdx_unary (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hJ : UnaryFn J) :
    UnaryFn fun w => colPivotSysIdx O (Z w) (S w) (M w) (P w) (Q w) (J w) :=
  rankPivotIdx_unary hQ hJ
    (colPrefixRankS_unary O hG hD (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hS)
      hM.lift hP.lift hQ.lift UnaryFn.index)

/-- The selected column is exactly the column in the mathematical basis. Together with
`colBasis_range` and `colBasis_full`, this gives a full-rank representation of the span. -/
theorem colPivotSysIdx_eq {z : List Bool} {m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p))
    (hD : widthD (G z) (m + p) ≤ D z)
    {Qi : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) (A z))}
    (h₁ : sys.square (A z) * Qi = 1) (h₂ : Qi * sys.square (A z) = 1)
    (j : Fin (rightRank (sys.outMat (A z) * Qi * sys.inMat (A z)))) :
    colPivotSysIdx O z (sysCode F z sys) m p q j.val =
      (colBasisIdx (sys.outMat (A z) * Qi * sys.inMat (A z)) j).val := by
  change rankPivotIdx (colPrefixRankS O z (sysCode F z sys) m p q) q j.val =
    rankPivotIdx (colPrefixRank (sys.outMat (A z) * Qi * sys.inMat (A z))) q j.val
  unfold rankPivotIdx
  apply firstIdx_congr
  intro i _
  rw [colPrefixRankS_eq O sys i hD h₁ h₂, colPrefixRankS_eq O sys (i + 1) hD h₁ h₂]

end Counting.OptFP

