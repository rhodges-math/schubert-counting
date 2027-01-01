module

public import SchubertCounting.Paper.CountingProbePairCodeBlocks

/-!
# The computation of Theorem 6.12 runs in polynomial time, as a subroutine

`probePairBlocksRawS_FP` bounds the computation as a function of its input `z`. A caller that
computes the input `z` itself (Corollary 6.13, the verifier of Theorem 1.1) needs the bound with
`z` replaced by a polynomial-time function of the caller's input.

* `probePairBlocksZ_FP`: **the computation runs in polynomial time on computed inputs**.
* `probePairWidthZ_unary`: the word width `U` is a unary function of the caller's input.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming FixedJoin ScalarBlocks

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

variable {Z A CX CY X : List Bool → List Bool} {S W Rr Cc : List Bool → ℕ}

/-- **The word width on computed inputs** is a unary function. -/
theorem probePairWidthZ_unary (hZ : Z ∈ FP) (hW : UnaryFn W) :
    UnaryFn fun q => probePairWidth B hG hN (Z q) (W q) :=
  (hW.add ((UnaryFn.const 10).mul ((probePairBudget_unary B hG hN).comp hZ))).add
    (UnaryFn.const 4)

private theorem rowZ_FP (hZ : Z ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hX : X ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) (hR' : UnaryFn Rr) (hC : UnaryFn Cc) :
    (fun q => probePairRowS B hG hR hN (Z q) (CX q) (CY q) (X q) (S q) (W q) (Rr q) (Cc q))
      ∈ FP := by
  have u := fun {f : List Bool → ℕ} (hf : UnaryFn f) => hf.comp hZ
  have hU' := probePairWidthZ_unary B hG hN hZ hW
  exact FPPred.ite_mem_FP (blockZeroS_pred hZ hX hS (u (sizeP_unary B hG hN))
      (u (sizeQ_unary B hG hR hN)) hR' hC)
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (WordFn.zero hU').mem_FP)
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (take_mem_FP (runS_FP hZ
      (mem_FP_comp hZ (codeSX_FP B hG hN)) (mem_FP_comp hZ (codeSY_FP B hG hR hN)) hCX hCY hX
      (u hG) (u hR) (u (shapeX B hG hN).tupleSize_unary) (u (shapeY B hG hR hN).tupleSize_unary)
      (u (probePairBudget_unary B hG hN)) (u (sizeP_unary B hG hN))
      (u (sizeQ_unary B hG hR hN)) hU' hW hS hR' hC) hU'))

private theorem columnZ_FP (hZ : Z ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hX : X ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) (hC : UnaryFn Cc) :
    (fun q => probePairColumnS B hG hR hN (Z q) (CX q) (CY q) (X q) (S q) (W q) (Cc q))
      ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (flatMap_range_mem_FP' hS
    (rowZ_FP B hG hR hN (mem_FP_comp pairFst_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP hCX) (mem_FP_comp pairFst_mem_FP hCY)
      (mem_FP_comp pairFst_mem_FP hX) hS.lift hW.lift UnaryFn.idx hC.lift))

/-- **The computation of Theorem 6.12 runs in polynomial time on computed inputs**: for
polynomial-time `Z`, `A`, `CX`, `CY` and unary `S`, `W`, so is
`q ↦ probePairBlocksRawS (Z q) (A q) (CX q) (CY q) (S q) (W q)`. -/
theorem probePairBlocksZ_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) :
    (fun q => probePairBlocksRawS B hG hR hN (Z q) (A q) (CX q) (CY q) (S q) (W q)) ∈ FP := by
  have hP := (sizeP_unary B hG hN).comp hZ
  have hQ := (sizeQ_unary B hG hR hN).comp hZ
  have hn := (hS.mul hP).mul hQ
  have hSX := mem_FP_comp hZ (codeSX_FP B hG hN)
  have hSY := mem_FP_comp hZ (codeSY_FP B hG hR hN)
  have hM : (fun q => probePairMatS B hG hR hN (Z q) (A q) (S q)) ∈ FP :=
    initMatS_FP hZ hA hSX hSY (hG.comp hZ) (hR.comp hZ) hS hP hQ
  have hInv := initInvS_FP (F := B.code) hZ hM hn
  have hTest : FPPred fun q => initInvertS B.code (Z q)
      (probePairMatS B hG hR hN (Z q) (A q) (S q))
      (S q * sizeP B hG hN (Z q) * sizeQ B hG hR hN (Z q)) = true :=
    initInvertS_pred hZ hA hSX hSY (hG.comp hZ) (hR.comp hZ) hS hP hQ
  have h1 : (fun q : List Bool => pairFst q) ∈ FP := pairFst_mem_FP
  exact FPPred.ite_mem_FP hTest
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (flatMap_range_mem_FP' hS
      (columnZ_FP B hG hR hN (mem_FP_comp h1 hZ) (mem_FP_comp h1 hCX) (mem_FP_comp h1 hCY)
        (mem_FP_comp h1 hInv) hS.lift hW.lift UnaryFn.idx)))
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (flatMap_range_mem_FP' hS (constFn_mem_FP _)))

end

end Counting.ProbePair
