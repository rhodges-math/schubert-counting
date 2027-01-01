module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarBit
public import SchubertCounting.Paper.CountingFixedJoinProductScalarReadback
public import SchubertCounting.Paper.CountingFixedJoinProductTransportCode
public import SchubertCounting.Paper.CountingFixedJoinDigitLoopSpec

/-! # Correctness of a packed signed digit of the scalar algorithm -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open FPLinearAlgebra Matrix LinearProgramming SkewFields

variable (F : FieldCode) {z : List Bool} {D S : Type} [DivisionRing D] [Field S] [Algebra (F.K z) D]
variable {l r s hX hY h : ℕ}
variable (M : ProductScalarModel (F.K z) D S (Fin l) (Fin r) s hX hY h)

local notation "Coeffs" => Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur (F.K z))
local notation "budget" => (2 * hX * s)
local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint (Fin l) × JoinPoint (Fin r))

/-- The packed digit and the typed digit have the same result on an exact input state. -/
theorem productSignedOrderStepS_correct (C : Coeffs) (u v : Fin s → F.K z)
    (bitsX : Fin l → Bool) (bitsY : Fin r → Bool)
    (costX costY : List Bool) (U W t : ℕ)
    (hBitsX : ∀ k : Fin (l + 1),
        (joinDigitFlagsS costX W (t - 1) l (decide (t = 0)))[k.val]?.getD false =
      (finSuccEquiv l k).elim (decide (t = 0)) bitsX)
    (hBitsY : ∀ k : Fin (r + 1),
        (joinDigitFlagsS costY W (t - 1) r (decide (t = 0)))[k.val]?.getD false =
      (finSuccEquiv r k).elim (decide (t = 0)) bitsY)
    (hC : IsUnit (M.square C)) (a : ℤ)
    (state : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY (6 * budget))
    (hO : ProductHasOrder (M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v)) a)
    (hs : state.Represents a (M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v))) :
    ∃ next, productOrderBit M.TX M.TY M.eX M.eY budget (decide (t = 0)) bitsX bitsY
        state = some next ∧
      productSignedOrderStepS F z (FPNormRank.subCode F z l hX M.TX) (FPNormRank.subCode F z r hY
          M.TY)
        costX costY (productOrderStateCode F U state) (productShapeOf (l := l) (r := r) M.eX M.eY)
        budget U W t = productOrderStateCode F U next := by
  let b := budget
  let sgn : Bool := decide (t = 0)
  let c : ℕ := if t = 0 then 1 else 0
  have hc : productSignCorrection sgn = (c : ℤ) := by
    by_cases ht : t = 0 <;> simp [c, sgn, productSignCorrection, ht]
  let flagsX := joinDigitFlagsS costX W (t - 1) l sgn
  let flagsY := joinDigitFlagsS costY W (t - 1) r sgn
  let X := FPNormRank.subCode F z l hX M.TX
  let Y := FPNormRank.subCode F z r hY M.TY
  let u₀ : Fin s → Laur (F.K z) := MNSeries.C ∘ u
  let v₀ : Fin s → Laur (F.K z) := MNSeries.C ∘ v
  let bitX : Option (Fin l) → Bool := fun i => i.elim sgn bitsX
  let bitY : Option (Fin r) → Bool := fun j => j.elim sgn bitsY
  let C₀ := fun p => (C p).map orderLaurDouble
  let CY := productCorrectY sgn bitsY C₀
  let CX := productCorrectX sgn bitsX CY
  let d := productShapeOf (l := l) (r := r) M.eX M.eY
  obtain ⟨dY, dX, hC₀, hCY, hO₀, hr₀, hOY, -, hGroupY, hGroupX, -⟩ :=
    (M.digit_phases C u v sgn bitsX bitsY hC).2.2 a state hO hs
  let aY := dY + productSignCorrection sgn
  let aX := dX + productSignCorrection sgn
  have hb : 0 < b := M.budget_pos
  have hGroupY' : GroupUpdateCorrect base b c aY state.double
      (if r = 0 then none else some (updateYTables M.TY M.eY b bitY)) (M.output CY u₀ v₀) :=
    by
      change GroupUpdateCorrect base b (productSignCorrection sgn) aY state.double
        (if Fintype.card (Fin r) = 0 then none else some (updateYTables M.TY M.eY b bitY))
        (M.output CY u₀ v₀) at hGroupY
      rwa [Fintype.card_fin, hc] at hGroupY
  have hRawY (_ : r ≠ 0) :
      secondProductUpdateS F z (productTablesCode F state.double.table) Y flagsY d
      (2 * (6 * b)) b =
          productTablesCode F (updateYTables M.TY M.eY b bitY state.double.table) := by
    let O : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY (2 * (6 * b)) := fun p =>
      truncColumns _ (piScale (2 * (b : ℤ) - 2 * a) (M.output (productYBitCoeffs bitY C₀) u₀ v₀ p))
    have hRead := M.readbackY C₀ u₀ v₀ bitY (2 * a) hC₀ hO₀ state.double hr₀
    have hT : updateYTables M.TY M.eY b bitY state.double.table = O :=
      updateYTables_eq M.TY M.eY b bitY state.double.table O hRead
    rw [hT]
    exact secondProductUpdateS_of_readbacks F state.double.table O M.TY M.eX M.eY b
        flagsY bitY hBitsY
      (fun x y => hRead (x, y))
  obtain ⟨mid, hMidStep, hMidRep, hMidCode⟩ :=
    productGroupCode_correct F (M := 9 * b) M.eX M.eY b c U aY (r = 0) (by omega)
        (by omega) state.double
      (updateYTables M.TY M.eY b bitY) (M.output CY u₀ v₀) _ hRawY hGroupY'
  have hGroupX' : GroupUpdateCorrect base b c aX mid
      (if l = 0 then none else some (updateXTables M.TX M.eX b bitX)) (M.output CX u₀ v₀) :=
    by
      have hh := hGroupX mid hMidRep
      change GroupUpdateCorrect base b (productSignCorrection sgn) aX mid
        (if Fintype.card (Fin l) = 0 then none else some (updateXTables M.TX M.eX b bitX))
        (M.output CX u₀ v₀) at hh
      rwa [Fintype.card_fin, hc] at hh
  have hRawX (_ : l ≠ 0) : firstProductUpdateS F z (productTablesCode F mid.table) X flagsX d
      (9 * b) b = productTablesCode F (updateXTables M.TX M.eX b bitX mid.table) := by
    let O : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY (9 * b) := fun p =>
      truncColumns _ (piScale (2 * (b : ℤ) - aY) (M.output (productXBitCoeffs bitX CY) u₀ v₀ p))
    have hRead := M.readbackX CY u₀ v₀ bitX aY hCY hOY mid hMidRep
    have hT : updateXTables M.TX M.eX b bitX mid.table = O :=
      updateXTables_eq M.TX M.eX b bitX mid.table O hRead
    rw [hT]
    exact firstProductUpdateS_of_readbacks F mid.table O M.TX M.eX M.eY b flagsX bitX hBitsX
      (fun x y => hRead (x, y))
  obtain ⟨next, hNextStep, -, hNextCode⟩ :=
    productGroupCode_correct F (M := 6 * b) M.eX M.eY b c U aX (l = 0) (by omega) (by omega) mid
      (updateXTables M.TX M.eX b bitX) (M.output CX u₀ v₀) _ hRawX hGroupX'
  have hYCode : secondProductGroupS F z Y flagsY (word U state.double.order)
      (productTablesCode F state.double.table) d b c = productOrderStateCode F U mid := by
    change (if r = 0 then keepProductGroupS F z (word U state.double.order)
      (productTablesCode F state.double.table) d (2 * (6 * b)) (9 * b)
      else normalizeCoeffTablesS F z
        (secondProductUpdateS F z (productTablesCode F state.double.table) Y flagsY d
            (2 * (6 * b)) b)
        (word U state.double.order) d.capacity d.capacity (2 * (6 * b)) (9 * b) d.points 0 b c) = _
    exact hMidCode
  have hXCode : firstProductGroupS F z X flagsX (word U mid.order)
      (productTablesCode F mid.table) d b c = productOrderStateCode F U next := by
    change (if l = 0 then keepProductGroupS F z (word U mid.order)
      (productTablesCode F mid.table) d (9 * b) (6 * b)
      else normalizeCoeffTablesS F z
          (firstProductUpdateS F z (productTablesCode F mid.table) X flagsX d (9 * b) b)
        (word U mid.order) d.capacity d.capacity (9 * b) (6 * b) d.points 0 b c) = _
    exact hNextCode
  refine ⟨next, ?_, ?_⟩
  · change orderTwoListBit base b (productSignCorrection sgn) (productSignCorrection sgn) state
        (if Fintype.card (Fin r) = 0 then none else some (updateYTables M.TY M.eY b bitY))
        (if Fintype.card (Fin l) = 0 then none
            else some (updateXTables M.TX M.eX b bitX)) = some next
    rw [Fintype.card_fin, Fintype.card_fin, hc]
    unfold orderTwoListBit
    rw [hMidStep]
    exact hNextStep
  · change productSignedOrderStepS F z X Y costX costY (productOrderStateCode F U state)
      d b U W t = productOrderStateCode F U next
    exact productSignedOrderStepS_of_groups F X Y costX costY M.eX M.eY b U W t state next mid
      hYCode hXCode

end Counting.FixedJoin.ProductScalarModel
