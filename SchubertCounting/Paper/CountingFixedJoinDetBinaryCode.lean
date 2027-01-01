module

public import SchubertCounting.Paper.CountingFixedJoinDetOrderCode
public import SchubertCounting.Paper.CountingFixedJoinComputedPair
public import SchubertCounting.Paper.CountingOrderDigitRankPort

/-! # The fixed-product determinant algorithm on the binary input port -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming OrderDigitPort

/-- The matrix size read from the binary port is a unary polynomial-time number. -/
theorem detPortSize_unary : UnaryFn OrderDigitPort.size :=
  UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)

/-- The number of first-group letters read from the binary port is a unary polynomial-time
number. -/
theorem detPortFirst_unary : UnaryFn firstLetters :=
  UnaryFn.length (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP)

/-- The number of second-group letters read from the binary port is a unary polynomial-time
number. -/
theorem detPortSecond_unary : UnaryFn secondLetters :=
  UnaryFn.length (mem_FP_comp
    (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) pairFst_mem_FP)

private theorem detPortWidth_unary : UnaryFn costWidth :=
  UnaryFn.length (mem_FP_comp
    (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) pairSnd_mem_FP)

private theorem detPortCoefficients_FP : coefficientTable ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

private theorem detPortCosts_FP : costWords ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

/-- The computed tuple for the first alphabet of a binary determinant packet. -/
noncomputable def detBinaryFirst : FoldedTupleShape :=
  FoldedTupleShape.pairFirst foldedBinaryTable detPortFirst_unary detPortSize_unary

/-- The computed tuple for the second alphabet of a binary determinant packet. -/
noncomputable def detBinarySecond : FoldedTupleShape :=
  FoldedTupleShape.pairSecond foldedBinaryTable detPortFirst_unary detPortSecond_unary
      detPortSize_unary

/-- The code dimensions match the same computed pair used by the scalar algorithm. -/
noncomputable def detBinaryShape : List Bool → ProductJoinCodeShape :=
  FoldedTupleShape.pairJoinShape foldedBinaryTable detPortFirst_unary detPortSecond_unary
      detPortSize_unary

/-- Read a consecutive group of signed costs and give each one an extra high-order bit. -/
def productDetCostExtendS (A : List Bool) (W start n : ℕ) : List Bool :=
  vecStr (W + 1) (fun i => wordInt (blockOf W A (start + i))) n

/-- Extending the cost words takes polynomial time. -/
theorem productDetCostExtendS_FP {A : List Bool → List Bool} {W I N : List Bool → ℕ}
    (hA : A ∈ FP) (hW : UnaryFn W) (hi : UnaryFn I) (hn : UnaryFn N) :
    (fun q => productDetCostExtendS (A q) (W q) (I q) (N q)) ∈ FP := by
  have hOld := blockOf_mem_FP hW.lift (mem_FP_comp pairFst_mem_FP hA) (hi.lift.add UnaryFn.idx)
  exact flatMap_range_mem_FP' hn
    (Ellipsoid.WordFn.wordInt (hW.lift.add (UnaryFn.const 1)) hOld
      (fun q => by rw [length_blockOf]; omega)).mem_FP

/-- The internal packet uses the fixed-product code and the two extended cost lists. -/
noncomputable def productDetBinaryPacketS (q : List Bool) : List Bool :=
  let s := OrderDigitPort.size q
  let g := firstLetters q
  let r := secondLetters q
  let W := costWidth q
  let CX := productDetCostExtendS (costWords q) W 0 g
  let CY := productDetCostExtendS (costWords q) W g r
  productDetOrderS foldedBinaryTable.code q (FPNormRank.samplePortAffineCode s g r
      (coefficientTable q))
    (detBinaryFirst.tupleCode q) (detBinarySecond.tupleCode q) CX CY (detBinaryShape q) s W

/-- Write the existing determinant port's flag and signed answer. The empty
matrix has determinant order zero. -/
noncomputable def productDetBinaryRunS (q : List Bool) : List Bool :=
  let s := OrderDigitPort.size q
  let W := costWidth q
  if s = 0 then output s W (some 0)
  else
    let ans := productDetBinaryPacketS q
    if ans[0]?.getD false && ans[1]?.getD false then pair [true] (ans.drop 2)
    else output s W none

/-- Reading the binary packet takes polynomial time. -/
theorem productDetBinaryPacketS_FP : productDetBinaryPacketS ∈ FP :=
  productDetOrderS_FP foldedBinaryTable.code id_mem_FP
    (FPNormRank.samplePortAffineCode_FP detPortSize_unary detPortFirst_unary detPortSecond_unary
        detPortCoefficients_FP)
    detBinaryFirst.tupleCode_FP detBinarySecond.tupleCode_FP
    (productDetCostExtendS_FP detPortCosts_FP detPortWidth_unary
      (UnaryFn.const 0) detPortFirst_unary)
    (productDetCostExtendS_FP detPortCosts_FP detPortWidth_unary detPortFirst_unary
        detPortSecond_unary)
    (FoldedTupleShape.pairJoinShape_unary foldedBinaryTable detPortFirst_unary detPortSecond_unary
        detPortSize_unary)
    detPortSize_unary detPortWidth_unary

end Counting.FixedJoin
