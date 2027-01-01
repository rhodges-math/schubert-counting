module

public import SchubertCounting.Paper.CountingFixedJoinProductXSection

/-! # Laurent coefficient transformations for a signed product digit -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ℕ}

local notation "Coeffs" => Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)

/-- The uniform correction applied at either group of the sign digit. -/
def productSignCorrection (signStep : Bool) : ℤ := if signStep then 1 else 0

/-- The increment of the cost of a letter in the group being updated. -/
def productDigitIncrement (signStep bit : Bool) : ℤ :=
  (bit.toNat : ℤ) - productSignCorrection signStep

/-- The exact coefficient family after the second-list solve and sign correction. -/
noncomputable def productCorrectY (signStep : Bool) (bits : κ → Bool) (C : Coeffs) : Coeffs :=
  fun l => piScale (-productSignCorrection signStep)
    (productYBitCoeffs (fun j => j.elim signStep bits) C l)

/-- The exact coefficient family after the first-list solve and sign correction. -/
noncomputable def productCorrectX (signStep : Bool) (bits : ι → Bool) (C : Coeffs) : Coeffs :=
  fun l => piScale (-productSignCorrection signStep)
    (productXBitCoeffs (fun i => i.elim signStep bits) C l)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The correction of the second group scales each second-group letter by its digit increment. -/
theorem productCorrectY_apply (signStep : Bool) (bits : κ → Bool) (C : Coeffs)
    (l : Option (ι ⊕ κ)) :
    productCorrectY signStep bits C l =
      piScale (l.elim 0
          (Sum.elim (fun _ => 0) (fun j => productDigitIncrement signStep (bits j)))) (C l) := by
  refine Matrix.ext fun i j => ?_
  cases l with
  | none => cases signStep <;> simp [productCorrectY, productYBitCoeffs, productSignCorrection,
      piScale, ← mul_assoc, piPow_mul, piPow_zero]
  | some l =>
    cases l with
    | inl a => cases signStep <;> simp [productCorrectY, productYBitCoeffs, productSignCorrection,
        piScale, ← mul_assoc, piPow_mul, piPow_zero]
    | inr a => simp [productCorrectY, productYBitCoeffs, productDigitIncrement, piScale,
        ← mul_assoc, piPow_mul, sub_eq_add_neg, add_comm]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The correction of the first group scales each first-group letter by its digit increment. -/
theorem productCorrectX_apply (signStep : Bool) (bits : ι → Bool) (C : Coeffs)
    (l : Option (ι ⊕ κ)) :
    productCorrectX signStep bits C l =
      piScale (l.elim 0
          (Sum.elim (fun i => productDigitIncrement signStep (bits i)) (fun _ => 0))) (C l) := by
  refine Matrix.ext fun i j => ?_
  cases l with
  | none => cases signStep <;> simp [productCorrectX, productXBitCoeffs, swapProductCoeffs,
      productYBitCoeffs, productSignCorrection, piScale, ← mul_assoc, piPow_mul, piPow_zero]
  | some l =>
    cases l with
    | inl a => simp [productCorrectX, productXBitCoeffs, swapProductCoeffs, productYBitCoeffs,
        productDigitIncrement, piScale, ← mul_assoc, piPow_mul, sub_eq_add_neg, add_comm]
    | inr a => cases signStep <;> simp [productCorrectX, productXBitCoeffs, swapProductCoeffs,
        productYBitCoeffs, productSignCorrection, piScale, ← mul_assoc, piPow_mul, piPow_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem piScale_zero (A : Matrix (Fin s) (Fin s) (Laur E)) : piScale 0 A = A := by
  ext i j : 1
  simp [piScale, piPow_zero]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- With no second-group letters the correction does nothing. -/
theorem productCorrectY_empty (signStep : Bool) (bits : κ → Bool) (C : Coeffs)
    (h : Fintype.card κ = 0) : productCorrectY signStep bits C = C := by
  let : IsEmpty κ := Fintype.card_eq_zero_iff.mp h
  funext l
  rw [productCorrectY_apply]
  cases l with
  | none => exact piScale_zero _
  | some l => cases l with
    | inl _ => exact piScale_zero _
    | inr j => exact isEmptyElim j

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- With no first-group letters the correction does nothing. -/
theorem productCorrectX_empty (signStep : Bool) (bits : ι → Bool) (C : Coeffs)
    (h : Fintype.card ι = 0) : productCorrectX signStep bits C = C := by
  let : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
  funext l
  rw [productCorrectX_apply]
  cases l with
  | none => exact piScale_zero _
  | some l => cases l with
    | inl i => exact isEmptyElim i
    | inr _ => exact piScale_zero _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Double the parameter and apply the sign corrections of both groups. -/
noncomputable def productSignedDigit (signStep : Bool) (bitsX : ι → Bool) (bitsY : κ → Bool)
    (C : Coeffs) : Coeffs :=
  productCorrectX signStep bitsX
      (productCorrectY signStep bitsY (fun l => (C l).map orderLaurDouble))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem doubleValued (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (wX : ι → ℤ) (wY : κ → ℤ) :
    (fun l => (OrderPrice.valuedCoefficients C (Sum.elim wX wY) l).map orderLaurDouble) =
      OrderPrice.valuedCoefficients C (Sum.elim (fun i => 2 * wX i) (fun j => 2 * wY j)) := by
  funext l
  refine Matrix.ext fun i j => ?_
  cases l with
  | none => simp [OrderPrice.valuedCoefficients, piPow_zero, sampleDouble_C]
  | some l => cases l <;>
      simp [OrderPrice.valuedCoefficients, map_mul, sampleDouble_C, orderLaurDouble_piPow]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem correctedYValued (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (sgn : Bool) (bits : κ → Bool) (wX : ι → ℤ) (wY : κ → ℤ) :
    productCorrectY sgn bits (OrderPrice.valuedCoefficients C (Sum.elim wX wY)) =
      OrderPrice.valuedCoefficients C
        (Sum.elim wX (fun j => wY j + productDigitIncrement sgn (bits j))) := by
  funext l
  rw [productCorrectY_apply]
  cases l with
  | none => exact piScale_zero _
  | some l =>
    cases l with
    | inl a => exact piScale_zero _
    | inr a =>
      refine Matrix.ext fun i j => ?_
      let r := productDigitIncrement sgn (bits a)
      change piPow r * (MNSeries.C (C (some (.inr a)) i j) * piPow (wY a)) =
        MNSeries.C (C (some (.inr a)) i j) * piPow (wY a + r)
      rw [← mul_assoc, piPow_comm r, mul_assoc, piPow_mul, add_comm r]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem correctedXValued (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (sgn : Bool) (bits : ι → Bool) (wX : ι → ℤ) (wY : κ → ℤ) :
    productCorrectX sgn bits (OrderPrice.valuedCoefficients C (Sum.elim wX wY)) =
      OrderPrice.valuedCoefficients C
        (Sum.elim (fun i => wX i + productDigitIncrement sgn (bits i)) wY) := by
  funext l
  rw [productCorrectX_apply]
  cases l with
  | none => exact piScale_zero _
  | some l =>
    cases l with
    | inr a => exact piScale_zero _
    | inl a =>
      refine Matrix.ext fun i j => ?_
      let r := productDigitIncrement sgn (bits a)
      change piPow r * (MNSeries.C (C (some (.inl a)) i j) * piPow (wX a)) =
        MNSeries.C (C (some (.inl a)) i j) * piPow (wX a + r)
      rw [← mul_assoc, piPow_comm r, mul_assoc, piPow_mul, add_comm r]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The Laurent coefficient update implements signed doubling and addition of the two lists. -/
theorem productSignedDigit_valued (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (sgn : Bool) (bitsX : ι → Bool) (bitsY : κ → Bool) (wX : ι → ℤ) (wY : κ → ℤ) :
    productSignedDigit sgn bitsX bitsY (OrderPrice.valuedCoefficients C (Sum.elim wX wY)) =
      OrderPrice.valuedCoefficients C (Sum.elim
        (fun i => 2 * wX i + productDigitIncrement sgn (bitsX i))
        (fun j => 2 * wY j + productDigitIncrement sgn (bitsY j))) := by
  rw [productSignedDigit, doubleValued, correctedYValued, correctedXValued]

end Counting.FixedJoin
