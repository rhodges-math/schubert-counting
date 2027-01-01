module

public import SchubertCounting.Paper.CountingFPOptEchelon

/-!
# Computing the echelon pivots from rank queries

The row of pivot `j` is found by a bounded search for prefix rank `j` followed by a
rank increase. The predicate needs two calls to the prefix-rank query.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity LinearProgramming Matrix SkewFields

/-- A polynomial-time prefix-rank query gives a polynomial-time unary pivot index. -/
theorem rankPivotIdx_unary {N J : List Bool → ℕ} {R : List Bool → ℕ → ℕ}
    (hN : UnaryFn N) (hJ : UnaryFn J)
    (hR : UnaryFn fun w => R (pairFst w) (pairSnd w).length) :
    UnaryFn fun w => rankPivotIdx (R w) (N w) (J w) := by
  have hnext : UnaryFn fun w => R (pairFst w) ((pairSnd w).length + 1) :=
    (hR.comp (mem_FP_pair pairFst_mem_FP
      ((UnaryFn.index.add (UnaryFn.const 1)).replicate_mem_FP true))).of_eq fun w => by simp
  refine UnaryFn.firstIdx_of_iff hN
    ((FPPred.eq hR hJ.lift).and (FPPred.lt hJ.lift hnext)) fun w i _ => ?_
  simp

/-- The query needs to realize the matrix ranks only on the row prefixes that occur. -/
theorem rankPivotIdx_eq_echelonRows {D : Type*} [DivisionRing D] {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) D) (hB : rightRank B = k) {R : ℕ → ℕ}
    (hR : ∀ t ≤ n, R t = rowPrefixRank B t) (j : Fin k) :
    rankPivotIdx R n j.val = (echelonRows B hB j).val := by
  change rankPivotIdx R n j.val = rankPivotIdx (rowPrefixRank B) n j.val
  unfold rankPivotIdx
  refine firstIdx_congr fun i hi => ?_
  rw [hR i hi.le, hR (i + 1) (by omega)]

end Counting.OptFP
