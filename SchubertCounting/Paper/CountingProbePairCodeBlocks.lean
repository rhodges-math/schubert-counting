module

public import SchubertCounting.Paper.CountingProbePairCodeSizes
public import SchubertCounting.Paper.CountingProbePairCodeRunFP
public import SchubertCounting.Paper.CountingScalarBlocks

/-!
# The computation of Theorem 6.12 on codes (proof of Theorem 6.12, TeX 5646–5675)

The input is the code `A` of the pencil (its coefficient matrices of size `s`), the words `CX`,
`CY` of the exponents (width `W`) and, through the tuples of (8.27), the field table. The
computation forms `A_0(S_X, S_Y)` over `K`, tests its invertibility by Gaussian elimination and,
if it is invertible, computes its inverse; for every block `(r, c)` it returns `+∞` when the
block of the inverse vanishes, and otherwise the order stored after the run of the sign
iteration and the `W` digit iterations from the initial window of the block.

The answer has the layout of `Reserved.reservedBlocksRawS`: the invertibility bit, then for every
column `c` the bit `true` and the answers `productScalarRowCode U` of the blocks `(r, c)`, with
the word width `U = probePairWidth`; they are read with `ScalarBlocks.blockAnswer`.

* `probePairColumnS`, `probePairBlocksRawS`: the answers for one column and for all blocks.
* `probePairBlocksRawS_FP`: **they are computed in polynomial time.**
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming FixedJoin ScalarBlocks

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- The answer for the block `(r, c)` of the coded inverse `X`: `+∞` for a zero block, else the
order word after the run. -/
def probePairRowS (z CX CY X : List Bool) (s W r c : ℕ) : List Bool :=
  let U := probePairWidth B hG hN z W
  if blockZeroS B.code z X s (sizeP B hG hN z) (sizeQ B hG hR hN z) r c then
    [true, false] ++ word U 0
  else
    [true, true] ++ (runS B.code z (codeSX B hG hN z) (codeSY B hG hR hN z) CX CY X (G z) (R z)
      ((shapeX B hG hN).tupleSize z) ((shapeY B hG hR hN).tupleSize z) (probePairBudget B hG hN z)
      (sizeP B hG hN z) (sizeQ B hG hR hN z) U W s r c).take U

/-- The answers for the coordinate column `c` and all rows, from the coded inverse `X`. -/
def probePairColumnS (z CX CY X : List Bool) (s W c : ℕ) : List Bool :=
  [true] ++ (List.range s).flatMap fun r => probePairRowS B hG hR hN z CX CY X s W r c

/-- The code of `A_0(S_X, S_Y)` for the pencil code `A` of size `s`. -/
def probePairMatS (z A : List Bool) (s : ℕ) : List Bool :=
  initMatS B.code z A (codeSX B hG hN z) (codeSY B hG hR hN z) (G z) (R z) s (sizeP B hG hN z)
    (sizeQ B hG hR hN z)

/-- **The answers of Theorem 6.12 for all blocks** on codes: the invertibility bit of
`A_0(S_X, S_Y)`, then for every column `c` the answers for the blocks `(r, c)`. -/
def probePairBlocksRawS (z A CX CY : List Bool) (s W : ℕ) : List Bool :=
  let n := s * sizeP B hG hN z * sizeQ B hG hR hN z
  let M := probePairMatS B hG hR hN z A s
  if initInvertS B.code z M n then
    [true] ++ (List.range s).flatMap fun c =>
      probePairColumnS B hG hR hN z CX CY (initInvS B.code z M n) s W c
  else [false] ++ (List.range s).flatMap fun _ => [false]

variable {Z A CX CY X : List Bool → List Bool} {S W Rr Cc : List Bool → ℕ}

private theorem probePairRowS_FP (hZ : Z ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hX : X ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) (hR' : UnaryFn Rr) (hC : UnaryFn Cc) :
    (fun q => probePairRowS B hG hR hN (Z q) (CX q) (CY q) (X q) (S q) (W q) (Rr q) (Cc q))
      ∈ FP := by
  have u := fun {f : List Bool → ℕ} (hf : UnaryFn f) => hf.comp hZ
  have hU' : UnaryFn fun q => probePairWidth B hG hN (Z q) (W q) :=
    (hW.add ((UnaryFn.const 10).mul (u (probePairBudget_unary B hG hN)))).add (UnaryFn.const 4)
  exact FPPred.ite_mem_FP (blockZeroS_pred hZ hX hS (u (sizeP_unary B hG hN))
      (u (sizeQ_unary B hG hR hN)) hR' hC)
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (WordFn.zero hU').mem_FP)
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (take_mem_FP (runS_FP hZ
      (mem_FP_comp hZ (codeSX_FP B hG hN)) (mem_FP_comp hZ (codeSY_FP B hG hR hN)) hCX hCY hX
      (u hG) (u hR) (u (shapeX B hG hN).tupleSize_unary) (u (shapeY B hG hR hN).tupleSize_unary)
      (u (probePairBudget_unary B hG hN)) (u (sizeP_unary B hG hN))
      (u (sizeQ_unary B hG hR hN)) hU' hW hS hR' hC) hU'))

private theorem probePairColumnS_FP (hZ : Z ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hX : X ∈ FP) (hS : UnaryFn S) (hW : UnaryFn W) (hC : UnaryFn Cc) :
    (fun q => probePairColumnS B hG hR hN (Z q) (CX q) (CY q) (X q) (S q) (W q) (Cc q))
      ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (flatMap_range_mem_FP' hS
    (probePairRowS_FP B hG hR hN (mem_FP_comp pairFst_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP hCX) (mem_FP_comp pairFst_mem_FP hCY)
      (mem_FP_comp pairFst_mem_FP hX) hS.lift hW.lift UnaryFn.idx hC.lift))

/-- **The answers of Theorem 6.12 for all blocks are computed in polynomial time.** -/
theorem probePairBlocksRawS_FP (hA : A ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hS : UnaryFn S)
    (hW : UnaryFn W) :
    (fun z => probePairBlocksRawS B hG hR hN z (A z) (CX z) (CY z) (S z) (W z)) ∈ FP := by
  have hP := sizeP_unary B hG hN
  have hQ := sizeQ_unary B hG hR hN
  have hn := (hS.mul hP).mul hQ
  have hM : (fun z => probePairMatS B hG hR hN z (A z) (S z)) ∈ FP :=
    initMatS_FP id_mem_FP hA (codeSX_FP B hG hN) (codeSY_FP B hG hR hN) hG hR hS hP hQ
  have hInv := initInvS_FP (F := B.code) id_mem_FP hM hn
  have hTest : FPPred fun z => initInvertS B.code z (probePairMatS B hG hR hN z (A z) (S z))
      (S z * sizeP B hG hN z * sizeQ B hG hR hN z) = true :=
    initInvertS_pred id_mem_FP hA (codeSX_FP B hG hN) (codeSY_FP B hG hR hN) hG hR hS hP hQ
  have h1 : (fun q : List Bool => pairFst q) ∈ FP := pairFst_mem_FP
  exact FPPred.ite_mem_FP hTest
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (flatMap_range_mem_FP' hS
      (probePairColumnS_FP B hG hR hN h1 (mem_FP_comp h1 hCX) (mem_FP_comp h1 hCY)
        (mem_FP_comp h1 hInv) hS.lift hW.lift UnaryFn.idx)))
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (flatMap_range_mem_FP' hS (constFn_mem_FP _)))

end

end Counting.ProbePair
