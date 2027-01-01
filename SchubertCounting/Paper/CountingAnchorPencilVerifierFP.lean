module

public import SchubertCounting.Paper.CountingAnchorPencilVerifier

/-!
# The anchor-pencil test runs in polynomial time

Each part of the test of Theorem 6.16 is computed in polynomial time: the pencil, rows, columns
and packed costs, the applications of Theorem 6.12, and the final comparisons of packed values.
-/

@[expose] public section

namespace Counting.AnchorPencil

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer FixedJoin

local notation "Tbl" => foldedBinaryTable
local notation "hG" => firstCount_unary
local notation "hR" => secondCount_unary
local notation "hN" => sizeBound_unary

variable {Z : List Bool → List Bool} (hZ : Z ∈ FP)

include hZ

/-- Theorem 6.12 at a polynomial-time input string. -/
theorem productScalarRawS_comp_FP {A Rows V CX CY : List Bool → List Bool}
    {S W Count : List Bool → ℕ} (hA : A ∈ FP) (hRows : Rows ∈ FP) (hV : V ∈ FP)
    (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hS : UnaryFn S) (hW : UnaryFn W) (hCount : UnaryFn Count) :
    (fun q => productScalarRawS Tbl hG hR hN (Z q) (A q) (Rows q) (V q) (CX q) (CY q)
      (S q) (W q) (Count q)) ∈ FP := by
  have hShape := FoldedTupleShape.pairJoinShape_unary Tbl hG hR hN
  have hShapeZ : ProductJoinCodeShape.Unary (FoldedTupleShape.pairJoinShape Tbl hG hR hN ∘ Z) :=
    ⟨hShape.firstLetters.comp hZ, hShape.secondLetters.comp hZ, hShape.firstSize.comp hZ,
      hShape.secondSize.comp hZ, hShape.firstAnchor.comp hZ, hShape.secondAnchor.comp hZ⟩
  have hU := scalarProductWordWidth_unary hShapeZ hS (hW.add (UnaryFn.const 1))
  exact FPPred.ite_mem_FP (FPPred.eq hS (UnaryFn.const 0))
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (flatMap_range_mem_FP' hCount
      (Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (WordFn.zero hU.lift))))
    (productRowOrdersS_FP (Tbl).code hZ hA
      (mem_FP_comp hZ (FoldedTupleShape.pairFirst Tbl hG hN).tupleCode_FP)
      (mem_FP_comp hZ (FoldedTupleShape.pairSecond Tbl hG hR hN).tupleCode_FP) hRows hV
      (productDetCostExtendS_FP hCX hW (UnaryFn.const 0) (firstCount_unary.comp hZ))
      (productDetCostExtendS_FP hCY hW (UnaryFn.const 0) (secondCount_unary.comp hZ)) hShapeZ hS
      (hW.add (UnaryFn.const 1)) hCount)

/-- The block size `h` is a polynomial-time unary function. -/
theorem blockSize_unary : UnaryFn fun q => blockSize (Z q) :=
  (productScalarH0_unary Tbl hG hR hN).comp hZ

/-- The degree bound `B = s h²` is a polynomial-time unary function. -/
theorem gaussBound_unary : UnaryFn fun q => gaussBound (Z q) :=
  ((pencilSize_unary (mem_FP_comp hZ primeOf_mem_FP)).mul (blockSize_unary hZ)).mul
    (blockSize_unary hZ)

/-- The word width of the packed costs is a polynomial-time unary function. -/
theorem costW_unary : UnaryFn fun q => costW (Z q) :=
  costWidth_unary (mem_FP_comp hZ primeOf_mem_FP) (gaussBound_unary hZ)

omit hZ in
/-- The packed-cost width dominates the width of the scaled inverse. -/
theorem scaledInvWidth_le_costW (z : List Bool) : scaledInvWidth (primeOf z) ≤ costW z := by
  unfold costW costWidth
  omega

/-- The packed costs of the first chart are written in polynomial time. -/
theorem firstCosts_FP : (fun q => firstCosts (Z q)) ∈ FP := by
  have hY := mem_FP_comp (fst_comp hZ) primeOf_mem_FP
  have hW := (costW_unary hZ).lift
  exact flatMap_range_mem_FP' (firstCount_unary.comp hZ) (costRead_wordFn hW
    (fun q => scaledInvWidth_le_costW _) hY (gaussBound_unary hZ).lift UnaryFn.index).mem_FP

/-- The packed costs of the second chart are written in polynomial time. -/
theorem secondCosts_FP : (fun q => secondCosts (Z q)) ∈ FP := by
  have hY := mem_FP_comp (fst_comp hZ) primeOf_mem_FP
  have hW := (costW_unary hZ).lift
  exact flatMap_range_mem_FP' (secondCount_unary.comp hZ) (costRead_wordFn hW
    (fun q => scaledInvWidth_le_costW _) hY (gaussBound_unary hZ).lift
    ((firstCount_unary.comp hZ).lift.add UnaryFn.index)).mem_FP

/-- The output of Theorem 6.12 for the column `σ_a` is computed in polynomial time. -/
theorem anchorPacket_FP {A : List Bool → ℕ} (hA : UnaryFn A) :
    (fun q => anchorPacket (Z q) (A q)) ∈ FP := by
  have hY := mem_FP_comp hZ primeOf_mem_FP
  exact productScalarRawS_comp_FP hZ (pencilCode_FP hZ hY) (rowsCode_FP hZ hY)
    (columnCode_FP hZ hY hA) (firstCosts_FP hZ) (secondCosts_FP hZ) (pencilSize_unary hY)
    (costW_unary hZ) (numLower_unary (nOf_unary hY))

/-- The word width of the returned orders is a polynomial-time unary function. -/
theorem orderWidth_unary : UnaryFn fun q => orderWidth (Z q) := by
  have hShape := FoldedTupleShape.pairJoinShape_unary Tbl hG hR hN
  have hShapeZ : ProductJoinCodeShape.Unary (FoldedTupleShape.pairJoinShape Tbl hG hR hN ∘ Z) :=
    ⟨hShape.firstLetters.comp hZ, hShape.secondLetters.comp hZ, hShape.firstSize.comp hZ,
      hShape.secondSize.comp hZ, hShape.firstAnchor.comp hZ, hShape.secondAnchor.comp hZ⟩
  exact scalarProductWordWidth_unary hShapeZ (pencilSize_unary (mem_FP_comp hZ primeOf_mem_FP))
    ((costW_unary hZ).add (UnaryFn.const 1))

omit hZ in
/-- The packed-cost width is at most the order width. -/
theorem costW_le_orderWidth (z : List Bool) : costW z + 2 ≤ orderWidth z + 2 := by
  unfold orderWidth scalarProductWordWidth
  omega

variable {A P : List Bool → ℕ} (hA : UnaryFn A) (hP : UnaryFn P)

include hA hP

/-- The returned entry for `ρ_p` and `σ_a` is computed in polynomial time. -/
theorem entryAt_FP : (fun q => entryAt (Z q) (A q) (P q)) ∈ FP :=
  blockOf_mem_FP ((orderWidth_unary hZ).add (UnaryFn.const 2))
    (drop_mem_FP (anchorPacket_FP hZ hA) (UnaryFn.const 1)) hP

/-- Finiteness of the returned order is decided in polynomial time. -/
theorem finiteAt_fpPred : FPPred fun q => FiniteAt (Z q) (A q) (P q) :=
  FPPred.of_flag (getBit_mem_FP (entryAt_FP hZ hA hP) (UnaryFn.const 1))

/-- The returned finite order is written in polynomial time. -/
theorem orderAt_wordFn :
    WordFn (fun q => orderWidth (Z q) + 2) fun q => orderAt (Z q) (A q) (P q) :=
  Ellipsoid.WordFn.wordInt ((orderWidth_unary hZ).add (UnaryFn.const 2))
    (drop_mem_FP (entryAt_FP hZ hA hP) (UnaryFn.const 2)) fun q => by
      simp only [entryAt, List.length_drop, length_blockOf]
      omega

/-- The packed difference `λ(ω_p) - λ(ω_a)` is written in polynomial time. -/
theorem targetAt_wordFn :
    WordFn (fun q => orderWidth (Z q) + 2) fun q => targetAt (Z q) (A q) (P q) := by
  have hY := mem_FP_comp hZ primeOf_mem_FP
  have hX := (orderWidth_unary hZ).add (UnaryFn.const 2)
  have hWidth : ∀ q, scaledInvWidth (primeOf (Z q)) ≤ orderWidth (Z q) + 2 := fun q =>
    (scaledInvWidth_le_costW _).trans ((Nat.le_add_right _ 2).trans (costW_le_orderWidth _))
  exact (posRead_wordFn hX hWidth hY (gaussBound_unary hZ) hP).sub
    (posRead_wordFn hX hWidth hY (gaussBound_unary hZ) (ancPos_ufam.at hY hA))

omit hA in
/-- Whether the lower position with a given number is an anchor is decided in polynomial time. -/
theorem isAnchorNumber_fpPred : FPPred fun q => IsAnchorNumber (Z q) (P q) := by
  have hY := mem_FP_comp (fst_comp hZ) primeOf_mem_FP
  have hM : UnaryFn fun q => nAl (primeOf (Z q)) := alRk_ufam.at (mem_FP_comp hZ primeOf_mem_FP)
    (numLower_unary (nOf_unary (mem_FP_comp hZ primeOf_mem_FP)))
  refine (FPPred.exists_lt hM (FPPred.eq (ancPos_ufam.at hY UnaryFn.index) hP.lift)).of_iff
    fun q => ?_
  simp only [IsAnchorNumber, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

end Counting.AnchorPencil
