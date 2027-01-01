module

public import SchubertCounting.Paper.CountingAnchorBlockVerifier
public import SchubertCounting.Paper.CountingAnchorPencilVerifierFP

/-!
# The test of Theorem 6.16 runs in polynomial time

Each part of the test of Theorem 6.16 is computed in polynomial time in the bit length of the
triple, the label and the basis: the pencil, its rows and columns, the packed values of
`Q_{ω,L}` and of `ω`, the application of Corollary 6.13 (the procedure of Theorem 6.12 on all
blocks), the indices of the blocks read, and the final comparisons of packed values.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer FixedJoin
  AnchorPencil AnchorBasis

local notation "Tbl" => foldedBinaryTable
local notation "hG" => firstCount_unary
local notation "hR" => secondCount_unary
local notation "hN" => blkSizeBound_unary

variable {Z : List Bool → List Bool} (hZ : Z ∈ FP)

include hZ

/-- The matrix size of Corollary 6.13 is a unary function. -/
theorem blkH_unary : UnaryFn fun q => blkH (Z q) :=
  (VectorBlocks.vbH_computable Tbl hG hR hN).1.comp hZ

/-- The degree bound is a unary function. -/
theorem blkGaussBound_unary : UnaryFn fun q => blkGaussBound (Z q) :=
  ((pencilSize_unary (mem_FP_comp hZ primeOf_mem_FP)).mul (blkH_unary hZ)).mul
    (blkH_unary hZ)

/-- The cost width is a unary function. -/
theorem blkCostW_unary : UnaryFn fun q => blkCostW (Z q) :=
  packedWidth_unary hZ (blkGaussBound_unary (mem_FP_comp hZ pairFst_mem_FP))

omit hZ in
/-- The cost width holds the digit bound. -/
theorem digitWidth_le_blkCostW (z : List Bool) : digitWidth z ≤ blkCostW z :=
  digitWidth_le_packedWidth z _

/-- The packed values `λ(W_i)` are words at the cost width. -/
theorem blkCostAt_wordFn {I : List Bool → ℕ} (hI : UnaryFn I) :
    WordFn (fun q => blkCostW (Z q)) fun q => blkCostAt (Z q) (I q) :=
  packedValue_wordFn (blkCostW_unary hZ) hZ (blkGaussBound_unary (mem_FP_comp hZ pairFst_mem_FP))
    (fun q => digitWidth_le_blkCostW (Z q)) hI

/-- The packed costs of the first chart are computed in polynomial time. -/
theorem blkFirstCosts_FP : (fun q => blkFirstCosts (Z q)) ∈ FP :=
  flatMap_range_mem_FP' (firstCount_unary.comp (mem_FP_comp hZ pairFst_mem_FP))
    (blkCostAt_wordFn (fst_comp hZ) UnaryFn.index).mem_FP

/-- The packed costs of the second chart are computed in polynomial time. -/
theorem blkSecondCosts_FP : (fun q => blkSecondCosts (Z q)) ∈ FP :=
  flatMap_range_mem_FP' (secondCount_unary.comp (mem_FP_comp hZ pairFst_mem_FP))
    (blkCostAt_wordFn (fst_comp hZ)
      ((firstCount_unary.comp (mem_FP_comp (fst_comp hZ) pairFst_mem_FP)).add
        UnaryFn.index)).mem_FP

/-- **Corollary 6.13 applied to the pencil** is computed in polynomial time. -/
theorem blkAnswers_FP : (fun q => blkAnswers (Z q)) ∈ FP := by
  have hX := mem_FP_comp hZ pairFst_mem_FP
  have hY := mem_FP_comp hX primeOf_mem_FP
  have hA := pencilCode_FP (F := (Tbl).code) hX hY
  have hCX := blkFirstCosts_FP hZ
  have hCY := blkSecondCosts_FP hZ
  exact ProbePair.probePairBlocksZ_FP Tbl hG hR hN hX hA hCX hCY (pencilSize_unary hY)
    (blkCostW_unary hZ)

/-- The order width is a unary function. -/
theorem blkOrderWidth_unary : UnaryFn fun q => blkOrderWidth (Z q) :=
  ProbePair.probePairWidthZ_unary Tbl hG hN (mem_FP_comp hZ pairFst_mem_FP) (blkCostW_unary hZ)

/-- The comparison width is a unary function. -/
theorem blkCmpW_unary : UnaryFn fun q => blkCmpW (Z q) :=
  ((blkOrderWidth_unary hZ).add (blkCostW_unary hZ)).add (UnaryFn.const 3)

/-- The holder of the final value at a position is a unary function. -/
theorem blkHolder_unary {P : List Bool → ℕ} (hP : UnaryFn P) :
    UnaryFn fun q => blkHolder (Z q) (P q) := by
  have hY := mem_FP_comp (mem_FP_comp hZ pairFst_mem_FP) primeOf_mem_FP
  exact holder_unary hY (changeCount_unary hY) hP

variable {A P : List Bool → ℕ} (hA : UnaryFn A) (hP : UnaryFn P)

include hA hP

/-- The returned entries are computed in polynomial time. -/
theorem blkEntryAt_FP : (fun q => blkEntryAt (Z q) (A q) (P q)) ∈ FP := by
  have hY := mem_FP_comp (mem_FP_comp hZ pairFst_mem_FP) primeOf_mem_FP
  have hU := blkOrderWidth_unary hZ
  have hS := pencilSize_unary hY
  have hcol := blockOf_mem_FP ((UnaryFn.const 1).add (hS.mul (hU.add (UnaryFn.const 2))))
    (drop_mem_FP (blkAnswers_FP hZ) (UnaryFn.const 1)) ((changeCount_unary hY).add hA)
  exact blockOf_mem_FP (hU.add (UnaryFn.const 2)) (drop_mem_FP hcol (UnaryFn.const 1))
    ((blkHolder_unary hZ hP).sub (UnaryFn.const 1))

/-- Finiteness of a returned order is decided in polynomial time. -/
theorem blkFiniteAt_fpPred : FPPred fun q => BlkFiniteAt (Z q) (A q) (P q) :=
  (FPPred.eq (blkHolder_unary hZ hP) (UnaryFn.const 0)).not.and
    (FPPred.of_flag (getBit_mem_FP (blkEntryAt_FP hZ hA hP) (UnaryFn.const 1)))

/-- The returned orders are words. -/
theorem blkOrderAt_wordFn :
    WordFn (fun q => blkCmpW (Z q)) fun q => blkOrderAt (Z q) (A q) (P q) :=
  Ellipsoid.WordFn.wordInt (blkCmpW_unary hZ)
    (drop_mem_FP (blkEntryAt_FP hZ hA hP) (UnaryFn.const 2)) fun q => by
      simp only [blkEntryAt, ScalarBlocks.blockAnswer, List.length_drop, length_blockOf, blkCmpW]
      omega

/-- The packed targets are words. -/
theorem blkTargetAt_wordFn :
    WordFn (fun q => blkCmpW (Z q)) fun q => blkTargetAt (Z q) (A q) (P q) := by
  have hX := mem_FP_comp hZ pairFst_mem_FP
  have hY := mem_FP_comp hX primeOf_mem_FP
  have hW := blkCmpW_unary hZ
  have hM := blkGaussBound_unary hX
  have hle : ∀ q, digitWidth (Z q) ≤ blkCmpW (Z q) := fun q =>
    (digitWidth_le_blkCostW _).trans (by unfold blkCmpW; omega)
  exact (packedCoord_wordFn hW hZ hM hle hP).sub
    (packedCoord_wordFn hW hZ hM hle (ancPos_ufam.at hY hA))

/-- The packed inequality is decided in polynomial time. -/
theorem blkAtLeast_fpPred : FPPred fun q => BlkAtLeast (Z q) (A q) (P q) := by
  classical
  have hd := (blkOrderAt_wordFn hZ hA hP).sub (blkTargetAt_wordFn hZ hA hP)
  exact ((blkFiniteAt_fpPred hZ hA hP).not.or (Ellipsoid.FPPred.negW hd).not).of_iff fun q =>
    (imp_iff_not_or).symm

/-- The packed equality is decided in polynomial time. -/
theorem blkAttained_fpPred : FPPred fun q => BlkAttained (Z q) (A q) (P q) := by
  have hd := (blkOrderAt_wordFn hZ hA hP).sub (blkTargetAt_wordFn hZ hA hP)
  have hd' := (blkTargetAt_wordFn hZ hA hP).sub (blkOrderAt_wordFn hZ hA hP)
  exact (blkFiniteAt_fpPred hZ hA hP).and
    ((Ellipsoid.FPPred.negW hd).not.and (Ellipsoid.FPPred.negW hd').not)

omit hZ hA hP in
/-- **The test of Theorem 6.16 runs in polynomial time.** -/
theorem blockTestAccepts_fpPred : FPPred BlockTestAccepts := by
  classical
  have hI : (fun z : List Bool => z) ∈ FP := id_mem_FP
  have h1 : (fun q : List Bool => pairFst q) ∈ FP := pairFst_mem_FP
  have h2 : (fun q : List Bool => pairFst (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP h1
  have hFull : FPPred fun z => (blkAnswers z)[0]?.getD false = true :=
    FPPred.of_flag (getBit_mem_FP (blkAnswers_FP hI) (UnaryFn.const 0))
  have hY1 := mem_FP_comp h1 primeOf_mem_FP
  have hY2 := mem_FP_comp h2 primeOf_mem_FP
  have hNum : UnaryFn fun z => numLower (nOf (primeOf (pairFst z))) :=
    numLower_unary (nOf_unary hY1)
  have hAl : UnaryFn fun q => nAl (primeOf (pairFst (pairFst q))) :=
    alRk_ufam.at hY2 (numLower_unary (nOf_unary hY2))
  have hAll := FPPred.forall_lt hAl (blkAtLeast_fpPred h2 UnaryFn.index UnaryFn.index.lift)
  have hEx := FPPred.exists_lt hAl (blkAttained_fpPred h2 UnaryFn.index UnaryFn.index.lift)
  have hAnc := isAnchorNumber_fpPred h2 UnaryFn.index
  have hPos := FPPred.forall_lt hNum (hAnc.or (hAll.and hEx))
  refine (hFull.and hPos).of_iff fun z => ?_
  simp only [BlockTestAccepts, pairFst_pair, pairSnd_pair, List.length_replicate,
    or_iff_not_imp_left]

end Counting.AnchorBlock
