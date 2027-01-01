module

public import SchubertCounting.Paper.CountingFixedJoinComputedModel
public import SchubertCounting.Paper.CountingFixedJoinComputedPair
public import SchubertCounting.Paper.CountingFixedJoinScalarDetOrder
public import SchubertCounting.Paper.CountingFixedJoinScalarOrderModelSpec

/-! # The computed finite-field batch of scalar inverse orders -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields

noncomputable section

attribute [local irreducible] cycS

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance scalarComputedCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) :
    Field (Laur (RationalVarField k (Fin (m + 1)))) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) ι) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial ι (Laur (RationalVarField k (Fin (m + 1)))))))

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

local notation "RX" => FoldedTupleShape.pairFirst B hG hN
local notation "RY" => FoldedTupleShape.pairSecond B hG hR hN
local notation "shape" => FoldedTupleShape.pairJoinShape B hG hR hN

/-- The common generic multiple is read from the dimensions of the two fixed tuples. -/
def productScalarH0 (z : List Bool) : ℕ :=
  2 * (RX).tupleSize z * (RY).tupleSize z

/-- The common generic multiple is polynomial-time in unary. -/
theorem productScalarH0_unary : UnaryFn (productScalarH0 B hG hR hN) :=
  ((UnaryFn.const 2).mul (RX).tupleSize_unary).mul (RY).tupleSize_unary

private theorem scalarTupleSize_pos (Q : FoldedTupleShape) (z : List Bool) : 0 < Q.tupleSize z := by
  unfold FoldedTupleShape.tupleSize FoldedTupleShape.totalDegree FoldedTupleShape.cycle
    FoldedTupleShape.orbit foldedCycle foldedOrbitCount
  exact Nat.mul_pos (by positivity)
      (Nat.mul_pos (by positivity) (foldedBinaryWorkingDegree_pos _ _ _))

/-- The common generic multiple is positive. -/
theorem productScalarH0_pos (z : List Bool) : 0 < productScalarH0 B hG hR hN z :=
  Nat.mul_pos (Nat.mul_pos (by decide) (scalarTupleSize_pos RX z)) (scalarTupleSize_pos RY z)

/-- Use the same tuples for all state sizes within the given bound and for every row. -/
def productScalarComputedS (z A rows v CX CY : List Bool) (s width count : ℕ) : List Bool :=
  productRowOrdersS B.code z A ((RX).tupleCode z) ((RY).tupleCode z) rows v CX CY
    (shape z) s (width + 1) count

/-- Table construction and the shared full test and batched orders take polynomial bit time. -/
theorem productScalarComputedS_FP {A Rows V CX CY : List Bool → List Bool}
    {S W Cnt : List Bool → ℕ}
    (hA : A ∈ FP) (hRows : Rows ∈ FP) (hV : V ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) (hCnt : UnaryFn Cnt) :
    (fun z => productScalarComputedS B hG hR hN z (A z) (Rows z) (V z) (CX z) (CY z)
      (S z) (W z) (Cnt z)) ∈ FP :=
  productRowOrdersS_FP B.code id_mem_FP hA (RX).tupleCode_FP (RY).tupleCode_FP hRows hV hCX hCY
    (FoldedTupleShape.pairJoinShape_unary B hG hR hN) hS (hW.add (UnaryFn.const 1)) hCnt

/-- The intrinsic selected order equals the border order less the defining order. -/
def productScalarIntrinsicOrder {E : Type} [Field E] {g r s : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
    (a : Fin g ⊕ Fin r → ℤ) (u v : Fin s → E) : WithTop ℤ :=
  detOrder (twoGroupCostedPencil (productOrderBorder C u v) a) -
    detOrder (twoGroupCostedPencil C a)

/-- The cost of an index in `Fin t`, read from a cost function on the natural numbers. -/
abbrev batchOrdinalCost {t : ℕ} (cost : ℕ → ℤ) (i : Fin t) : ℤ := cost i.val

/-- A failed batch is precisely a singular square. For a full square, the batch
returns every order with its finite signed values fitting the advertised width. -/
theorem productScalarComputedS_correct (z : List Bool) (hv : B.Valid z) {s : ℕ}
    (hs : 0 < s) (hsN : s ≤ N z)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (width : ℕ) (costX costY : ℕ → ℤ)
    (hCostX : ∀ i : Fin (G z), Fits (width + 1) (costX i.val))
    (hCostY : ∀ j : Fin (R z), Fits (width + 1) (costY j.val))
    (v : Fin s → B.code.K z) (rows : List (Fin s → B.code.K z)) :
    let a := Sum.elim (batchOrdinalCost costX) (batchOrdinalCost costY)
    let packet := productScalarComputedS B hG hR hN z (productAffineCode B.code C)
      (productRowsCode B.code rows) (productVectorCode B.code v)
      (vecStr (width + 1) costX (G z)) (vecStr (width + 1) costY (R z)) s width rows.length
    let U := scalarProductWordWidth (shape z) s (width + 1)
    (¬ IsUnit (twoGroupCostedPencil C a) → packet = [false]) ∧
    (IsUnit (twoGroupCostedPencil C a) →
      packet = productScalarOrdersCode U
          (some (rows.map (fun u => productScalarIntrinsicOrder C a u v))) ∧
      ∀ (u : Fin s → B.code.K z) (e : ℤ), productScalarIntrinsicOrder C a u v = ↑e → Fits U e) := by
  dsimp only
  obtain ⟨m, M, hTX, hTY, hEX, hEY, hRational⟩ :=
    FoldedTupleShape.exists_productScalarModel RX RY z rfl hv hs (Nat.succ_le_succ hsN)
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ hsN))
  let _ : Finite ((RX).base.code.K z) :=
    Finite.of_injective (B.absoluteBasis hv).equivFun (B.absoluteBasis hv).equivFun.injective
  let ν := FoldedPassiveVar ((RY).active z) (m + 1)
  let _ : Algebra ((RX).base.code.K z) (Frac (RationalCyclicDivision ((RX).base.code.K z) m) ν) :=
    foldedCyclicFractionAlgebra (ι := ν) ((RX).base.code.K z) m
  let x := batchOrdinalCost (t := G z) costX
  let y := batchOrdinalCost (t := R z) costY
  let a := Sum.elim x y
  let base := productBaseFull C M.TX M.TY M.eX M.eY
  have hShape : shape z = productShapeOf (l := G z) (r := R z) M.eX M.eY := by
    change ProductJoinCodeShape.mk (G z) (R z) ((RX).tupleSize z) ((RY).tupleSize z) 0 0 =
      ProductJoinCodeShape.mk (G z) (R z) ((RX).tupleSize z) ((RY).tupleSize z) M.eX.val M.eY.val
    rw [hEX, hEY]
  have hZero : OrderPrice.valuedCoefficients C (fun _ => 0) = constantLaurentCoeffs C := by
    funext j
    refine Matrix.ext fun p q => ?_
    cases j <;> simp [OrderPrice.valuedCoefficients, constantLaurentCoeffs, piPow_zero]
  have he := M.square_detOrder_eq_costed hRational C (Nat.le_succ s) (fun _ => 0)
  have hEquiv : IsUnit (M.square (constantLaurentCoeffs C)) ↔
      IsUnit (twoGroupCostedPencil C (fun _ => 0)) := by
    have hOrd := (congrArg (fun V => detOrder (M.square V)) hZero).symm.trans he
    refine not_iff_not.mp ⟨?_, ?_⟩
    · exact fun hn => detOrder_eq_top_iff.mp (hOrd.symm.trans (detOrder_eq_top_iff.mpr hn))
    · exact fun hn => detOrder_eq_top_iff.mp (hOrd.trans (detOrder_eq_top_iff.mpr hn))
  have hBase : base = true ↔ IsUnit (twoGroupCostedPencil C a) :=
    (M.constantTest C (Nat.le_succ s)).trans (hEquiv.trans
      ((OrderPrice.twoGroupCosted_full_iff C _).trans
          (OrderPrice.twoGroupCosted_full_iff C a).symm))
  let U := scalarProductWordWidth (productShapeOf (l := G z) (r := R z) M.eX M.eY) s (width + 1)
  have hEnc := M.packedRowOrders_correct (RX).base.code C width costX costY v hCostX hCostY rows
  rw [productScalarComputedS, hTX, hTY, hShape]
  refine ⟨?_, ?_⟩
  · intro hn
    have hNot := (not_congr (M.constantTest C (Nat.le_succ s))).mp (mt hBase.mp hn)
    have hFail := M.scalarOrders_of_not_full C width x y v rows hNot
    exact hEnc.trans (congrArg (productScalarOrdersCode U) hFail)
  · intro hFull
    have h := hBase.mpr hFull
    have hOut := M.scalarOrders_eq_detOrderDeltas hRational C width x y hCostX hCostY v rows h
    change _ = some (rows.map (fun u => productScalarIntrinsicOrder C a u v)) at hOut
    refine ⟨hEnc.trans (congrArg (productScalarOrdersCode U) hOut), ?_⟩
    intro u e hOrder
    have hsRow := M.scalarOrders_eq_detOrderDeltas hRational C width x y hCostX hCostY v [u] h
    change _ = some [productScalarIntrinsicOrder C a u v] at hsRow
    exact (M.packedRowOrder_finite (RX).base.code C width costX costY v hCostX hCostY u
      (hsRow.trans (congrArg (fun d : WithTop ℤ => some [d]) hOrder))).2

end

end Counting.FixedJoin
