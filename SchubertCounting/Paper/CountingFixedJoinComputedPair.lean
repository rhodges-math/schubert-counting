module

public import SchubertCounting.Paper.CountingFoldedTupleProgram
public import SchubertCounting.Paper.CountingFixedJoinProductTableCode
public import SchubertCounting.Paper.CountingOrderDigitBinaryTable

/-! # The computed fixed tuples shared by the scalar and determinant engines -/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra FixedJoin

/-- The basis consisting of one supplies the binary multiplication table. -/
def foldedBinaryTable : FoldedFieldTable where
  dim := fun _ => 1
  table := FPNormRank.sampleBinaryTable
  dim_pos := fun _ => Nat.zero_lt_one
  dim_unary := UnaryFn.const 1
  table_FP := constFn_mem_FP _

/-- The binary field table is valid at every input. -/
theorem foldedBinaryTable_valid (z : List Bool) : foldedBinaryTable.Valid z :=
  FPNormRank.sampleBinaryTable_valid z

namespace FoldedTupleShape

variable (B : FoldedFieldTable) {L R S : List Bool → ℕ}

/-- The first tuple supports the pencil and all its scalar borders. -/
def pairFirst (hL : UnaryFn L) (hS : UnaryFn S) : FoldedTupleShape where
  base := B
  active := L
  sizeBound := fun x => S x + 1
  sizeBound_unary := hS.add (UnaryFn.const 1)
  active_unary := hL

/-- The second tuple covers the first tuple's joined systems. -/
noncomputable def pairSecond (hL : UnaryFn L) (hR : UnaryFn R) (hS : UnaryFn S) :
    FoldedTupleShape where
  base := B
  active := R
  sizeBound := fun x => 4 * (pairFirst B hL hS).tupleSize x * S x + 1
  sizeBound_unary :=
      (((UnaryFn.const 4).mul (pairFirst B hL hS).tupleSize_unary).mul hS).add (UnaryFn.const 1)
  active_unary := hR

/-- The dimensions and designated zero-based anchors of the computed tuple pair. -/
noncomputable def pairJoinShape (hL : UnaryFn L) (hR : UnaryFn R) (hS : UnaryFn S)
    (x : List Bool) : ProductJoinCodeShape :=
  ⟨L x, R x, (pairFirst B hL hS).tupleSize x, (pairSecond B hL hR hS).tupleSize x, 0, 0⟩

/-- The shape of the computed pair is polynomial-time in unary. -/
theorem pairJoinShape_unary (hL : UnaryFn L) (hR : UnaryFn R) (hS : UnaryFn S) :
    ProductJoinCodeShape.Unary (pairJoinShape B hL hR hS) :=
  ⟨hL, hR, (pairFirst B hL hS).tupleSize_unary, (pairSecond B hL hR hS).tupleSize_unary,
    UnaryFn.const 0, UnaryFn.const 0⟩

end FoldedTupleShape

end Counting
