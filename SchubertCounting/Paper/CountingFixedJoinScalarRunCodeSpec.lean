module

public import SchubertCounting.Paper.CountingFixedJoinScalarRunSpec
public import SchubertCounting.Paper.CountingFixedJoinProductDigitCodeSpec

/-! # Correctness of the packed signed run on encoded fixed tuples -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open FPLinearAlgebra LinearProgramming Matrix SkewFields

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY h : ℕ} {D S : Type}
  [DivisionRing D] [Field S] [Algebra (F.K z) D]

variable (M : ProductScalarModel (F.K z) D S (Fin l) (Fin r) s hX hY h)

local notation "K" => F.K z
local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint (Fin l) × JoinPoint (Fin r))
local notation "budget" => (2 * hX * s)
local notation "shape" => productShapeOf (l := l) (r := r) M.eX M.eY
local notation "XCode" => FPNormRank.subCode F z l hX M.TX
local notation "YCode" => FPNormRank.subCode F z r hY M.TY
local notation "State" => ProductOrderState (Fin l) (Fin r) K hX hY (6 * budget)

/-- The exact per-digit contract holds for the encoded first and second tuples. -/
theorem packedDigitSpec_subCode (CX CY : List Bool) (u v : Fin s → K) (U W : ℕ) :
    M.PackedDigitSpec F XCode YCode CX CY u v U W := by
  intro t _ C bitsX bitsY a state hC hO hRep hXBits hYBits
  exact M.productSignedOrderStepS_correct F C u v bitsX bitsY CX CY U W t hXBits hYBits hC
      a state hO hRep

/-- The packed signed run on the encoded fixed tuples returns the exact finite
order and represents it in the allocated signed word. -/
theorem signedRunS_enc
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) K) (u v : Fin s → K)
    (width : ℕ) (costX costY : ℕ → ℤ)
    (hCostX : ∀ i : Fin l, Fits (width + 1) (costX i.val))
    (hCostY : ∀ j : Fin r, Fits (width + 1) (costY j.val))
    (hFull : IsUnit (M.square (constantLaurentCoeffs C)))
    (hNonzero : M.output (constantLaurentCoeffs C) (MNSeries.C ∘ u) (MNSeries.C ∘ v) base ≠ 0) :
    let W := width + 1
    let U := scalarProductWordWidth shape s W
    let initial := productOrderInitial C M.TX M.TY M.eX M.eY u v budget
    let R := OrderPrice.valuedCoefficients C (Sum.elim
      (fun i : Fin l => costX i.val) (fun j : Fin r => costY j.val))
    let O := M.output R (MNSeries.C ∘ u) (MNSeries.C ∘ v)
    ∃ (a : ℤ) (next : State),
      productSignedOrderRunS F z XCode YCode (vecStr W costX l) (vecStr W costY r)
        (productTablesCode F initial.table) shape budget U W = productOrderStateCode F U next ∧
      ProductHasOrder O a ∧ next.Represents a O ∧ Fits U a :=
  M.signedRunS_correct F C u v XCode YCode width costX costY hCostX hCostY hFull hNonzero
    (M.packedDigitSpec_subCode F (vecStr (width + 1) costX l) (vecStr (width + 1) costY r) u v
      (scalarProductWordWidth shape s (width + 1)) (width + 1))

end Counting.FixedJoin.ProductScalarModel
