module

public import SchubertCounting.Paper.CountingFixedJoinScalarPublic
public import SchubertCounting.Paper.CountingAnchorPencilPacket

/-!
# The procedure of Theorem 6.12 for all blocks

For a pencil of size `t`, the procedure of Theorem 6.12 runs the computation of the orders
`ord_π(u A(π^a Z)⁻¹ v)` once for every coordinate column `v = e_c` of `Id_t`, with all
coordinate rows `u = e_r`, using the same tuples. The answer starts with the invertibility bit,
followed by the `t` answers, one per column, each listing the `t` orders of that column.

* `unitVecCode`, `unitRowsCode`: the codes of the coordinate column `e_c` and of the list of
  coordinate rows of `Id_t`.
* `productBlocksRawS`: the answers for all `t²` blocks.
* `productColumnRawS_FP`: the answers for one coordinate column are computed in polynomial time.
-/

@[expose] public section

namespace Counting.ScalarBlocks

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields FixedJoin

noncomputable section

section Codes

variable (F : FieldCode)

open Classical in
/-- **The code of the coordinate vector** `e_c` of length `s`. -/
def unitVecCode (z : List Bool) (s c : ℕ) : List Bool :=
  (List.range s).flatMap fun i => if i = c then F.one z else F.zero z

/-- **The code of the list of coordinate rows** `e_0, …, e_{s-1}`. -/
def unitRowsCode (z : List Bool) (s : ℕ) : List Bool :=
  (List.range s).flatMap fun r => unitVecCode F z s r

/-- The coordinate rows of `Id_s`, in order. -/
def coordRows (z : List Bool) (s : ℕ) : List (Fin s → F.K z) :=
  List.ofFn fun r : Fin s => Pi.single r 1

/-- There are `s` coordinate rows. -/
@[simp] theorem length_coordRows (z : List Bool) (s : ℕ) : (coordRows F z s).length = s := by
  simp [coordRows]

/-- The vector with entry one at the index `c` and zero elsewhere; zero for `c ≥ s`. -/
def unitVec (z : List Bool) (s c : ℕ) : Fin s → F.K z := fun i => if i.val = c then 1 else 0

/-- For an index `c < s`, `unitVec` is the coordinate vector `e_c`. -/
theorem unitVec_val (z : List Bool) {s : ℕ} (c : Fin s) : unitVec F z s c.val = Pi.single c 1 := by
  funext i
  by_cases h : i = c
  · subst h
    simp [unitVec]
  · simp [unitVec, h, Fin.val_ne_of_ne h]

/-- The code of `e_c` is the code of `unitVec`. -/
theorem unitVecCode_eq (z : List Bool) (s c : ℕ) :
    unitVecCode F z s c = productVectorCode F (z := z) (unitVec F z s c) := by
  classical
  unfold unitVecCode productVectorCode FieldCode.vecEnc
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < s := List.mem_range.mp hi
  have he : extZero (unitVec F z s c) i = if i = c then 1 else 0 := by
    rw [extZero, dite_eq_left hi']
    rfl
  rw [he]
  split_ifs
  · exact F.one_eq z
  · exact F.zero_eq z

/-- The code of the coordinate rows is the code of the list of rows. -/
theorem unitRowsCode_eq (z : List Bool) (s : ℕ) :
    unitRowsCode F z s = productRowsCode F (coordRows F z s) := by
  unfold unitRowsCode productRowsCode
  rw [length_coordRows]
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < s := List.mem_range.mp hi
  have hg : (coordRows F z s)[i]?.getD 0 = Pi.single ⟨i, hi'⟩ 1 := by
    simp [coordRows, hi']
  rw [hg, ← unitVec_val F z ⟨i, hi'⟩]
  exact unitVecCode_eq F z s i

variable {F} {Z : List Bool → List Bool} {S I : List Bool → ℕ}

/-- The codes of coordinate vectors are computed in polynomial time. -/
theorem unitVecCode_FP (hZ : Z ∈ FP) (hS : UnaryFn S) (hI : UnaryFn I) :
    (fun q => unitVecCode F (Z q) (S q) (I q)) ∈ FP := by
  classical
  have hZ' : (fun q => Z (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hS (FPPred.ite_mem_FP (FPPred.eq UnaryFn.index hI.lift)
    (mem_FP_comp hZ' F.one_FP) (mem_FP_comp hZ' F.zero_FP))

/-- The codes of the coordinate rows are computed in polynomial time. -/
theorem unitRowsCode_FP (hZ : Z ∈ FP) (hS : UnaryFn S) :
    (fun q => unitRowsCode F (Z q) (S q)) ∈ FP :=
  flatMap_range_mem_FP' hS (unitVecCode_FP (mem_FP_comp pairFst_mem_FP hZ) hS.lift UnaryFn.index)

end Codes

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- The answers of Theorem 6.12 for the coordinate column `e_c` and all coordinate rows. -/
def productColumnRawS (z A CX CY : List Bool) (s W c : ℕ) : List Bool :=
  productScalarRawS B hG hR hN z A (unitRowsCode B.code z s) (unitVecCode B.code z s c) CX CY
    s W s

/-- **The answers of Theorem 6.12 for all blocks**: the invertibility bit, then for every
column `c` the answers for the blocks `(r, c)`, `r = 0, …, s - 1`. -/
def productBlocksRawS (z A CX CY : List Bool) (s W : ℕ) : List Bool :=
  [(productColumnRawS B hG hR hN z A CX CY s W 0)[0]?.getD false] ++
    (List.range s).flatMap fun c => productColumnRawS B hG hR hN z A CX CY s W c

/-- The computation of Theorem 6.12 at a polynomial-time input string. -/
theorem productScalarRawS_compFP {Z A Rows V CX CY : List Bool → List Bool}
    {S W Count : List Bool → ℕ} (hZ : Z ∈ FP) (hA : A ∈ FP) (hRows : Rows ∈ FP) (hV : V ∈ FP)
    (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hS : UnaryFn S) (hW : UnaryFn W) (hCount : UnaryFn Count) :
    (fun q => productScalarRawS B hG hR hN (Z q) (A q) (Rows q) (V q) (CX q) (CY q)
      (S q) (W q) (Count q)) ∈ FP := by
  have hShape := FoldedTupleShape.pairJoinShape_unary B hG hR hN
  have hShapeZ : ProductJoinCodeShape.Unary (FoldedTupleShape.pairJoinShape B hG hR hN ∘ Z) :=
    ⟨hShape.firstLetters.comp hZ, hShape.secondLetters.comp hZ, hShape.firstSize.comp hZ,
      hShape.secondSize.comp hZ, hShape.firstAnchor.comp hZ, hShape.secondAnchor.comp hZ⟩
  have hU := scalarProductWordWidth_unary hShapeZ hS (hW.add (UnaryFn.const 1))
  exact FPPred.ite_mem_FP (FPPred.eq hS (UnaryFn.const 0))
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (flatMap_range_mem_FP' hCount
      (Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (WordFn.zero hU.lift))))
    (productRowOrdersS_FP (B).code hZ hA
      (mem_FP_comp hZ (FoldedTupleShape.pairFirst B hG hN).tupleCode_FP)
      (mem_FP_comp hZ (FoldedTupleShape.pairSecond B hG hR hN).tupleCode_FP) hRows hV
      (productDetCostExtendS_FP hCX hW (UnaryFn.const 0) (hG.comp hZ))
      (productDetCostExtendS_FP hCY hW (UnaryFn.const 0) (hR.comp hZ)) hShapeZ hS
      (hW.add (UnaryFn.const 1)) hCount)

/-- The answers for one coordinate column are computed in polynomial time. -/
theorem productColumnRawS_FP {Z A CX CY : List Bool → List Bool} {S W I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hS : UnaryFn S)
    (hW : UnaryFn W) (hI : UnaryFn I) :
    (fun q => productColumnRawS B hG hR hN (Z q) (A q) (CX q) (CY q) (S q) (W q) (I q)) ∈ FP :=
  productScalarRawS_compFP B hG hR hN hZ hA (unitRowsCode_FP hZ hS) (unitVecCode_FP hZ hS hI)
    hCX hCY hS hW hS

end

end Counting.ScalarBlocks
