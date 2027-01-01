module

public import SchubertCounting.Paper.CountingPrimeReadCode

/-!
# The readers of the output of the leading-data test are polynomial-time

`nthBlock_mem_FP`, `extCoord_unary`, `polyCoord_unary`, `coeffZero_fpPred` and `trailOf_unary`:
the entries of list codes, the coordinates of elements and of coefficients, the vanishing of a
coefficient and the lowest degree of a polynomial code are computed in polynomial time.
-/

@[expose] public section

namespace Counting

open Complexity

variable {X : List Bool → List Bool}

/-- Entries of list codes, at polynomial-time indices, are polynomial-time. -/
theorem nthBlock_mem_FP {K : List Bool → ℕ} (hX : X ∈ FP) (hK : UnaryFn K) :
    (fun z => nthBlock (X z) (K z)) ∈ FP := by
  have h := iterate_mem_FP pairSnd_mem_FP hX hK.mem_FP hX fun z n _ =>
    pairSnd_iterate_length_le (X z) n
  exact mem_FP_comp (mem_FP_of_eq h fun z => by rw [List.length_replicate]) pairFst_mem_FP

/-- Coordinates of element codes are polynomial-time. -/
theorem extCoord_unary {I : List Bool → ℕ} (hX : X ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => extCoord (X z) (I z) :=
  UnaryFn.length (nthBlock_mem_FP hX hI)

/-- Coordinates of coefficients of polynomial codes are polynomial-time. -/
theorem polyCoord_unary {I J : List Bool → ℕ} (hX : X ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    UnaryFn fun z => polyCoord (X z) (I z) (J z) :=
  extCoord_unary (nthBlock_mem_FP hX hI) hJ

/-- The vanishing of a coefficient (below a coordinate bound) is polynomial-time. -/
theorem coeffZero_fpPred {M J : List Bool → ℕ} (hX : X ∈ FP) (hM : UnaryFn M) (hJ : UnaryFn J) :
    FPPred fun z => ∀ l < M z, polyCoord (X z) (J z) l = 0 :=
  (FPPred.forall_lt hM (FPPred.eq (polyCoord_unary (mem_FP_comp pairFst_mem_FP hX) hJ.lift
    UnaryFn.index) (UnaryFn.const 0))).of_iff fun z => by
      simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Some coefficient below the bound is nonzero: polynomial-time. -/
theorem someCoeff_fpPred {M : List Bool → ℕ} (hX : X ∈ FP) (hM : UnaryFn M) :
    FPPred fun z => ∃ k < M z, ∃ l < M z, polyCoord (X z) k l ≠ 0 :=
  (FPPred.exists_lt hM (coeffZero_fpPred (mem_FP_comp pairFst_mem_FP hX) hM.lift
    UnaryFn.index).not).of_iff fun z => by
      simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
        not_forall, exists_prop, ne_eq]

/-- The lowest degree read off a polynomial code is polynomial-time. -/
theorem trailOf_unary {N : List Bool → ℕ} (hX : X ∈ FP) (hN : UnaryFn N) :
    UnaryFn fun z => trailOf (X z) (N z) := by
  have hX1 : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX
  have hX2 : (fun w => X (pairFst (pairFst w))) ∈ FP :=
    mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) hX
  have hA := FPPred.forall_lt (UnaryFn.index.add (UnaryFn.const 1))
    (coeffZero_fpPred hX2 hN.lift.lift UnaryFn.index)
  have hB := someCoeff_fpPred hX1 hN.lift
  refine (hN.count (hA.and hB)).of_eq fun z => ?_
  unfold trailOf
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Nat.lt_succ_iff]

end Counting
