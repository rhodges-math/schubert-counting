module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarBit
public import SchubertCounting.Paper.CountingFixedJoinProductScalarInit

/-! # Correctness of the signed scalar fold -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D] [DecidableEq E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h : ℕ}

variable (M : ProductScalarModel E D S ι κ s hX hY h)

local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint ι × JoinPoint κ)
local notation "budget" => (2 * hX * s)
local notation "C₀" => constantLaurentCoeffs

private theorem signIncrement {width : ℕ} {z : ℤ} (hz : |z| < (2 : ℤ) ^ width) :
    productDigitIncrement true (decide (0 ≤ z)) = signedOrderPrefix width 0 z := by
  rw [signedOrderPrefix_sign hz]
  by_cases h : 0 ≤ z
  · simp [productDigitIncrement, productSignCorrection, h, not_lt_of_ge h]
  · simp [productDigitIncrement, productSignCorrection, h, lt_of_not_ge h]

private theorem prefixIncrement {width j : ℕ} (hj : j < width) (z : ℤ) :
    2 * signedOrderPrefix width j z + productDigitIncrement false (signedOrderBit width j z) =
      signedOrderPrefix width (j + 1) z := by
  rw [signedOrderPrefix_step hj z]
  cases signedOrderBit width j z <;> simp [productDigitIncrement, productSignCorrection]

omit [DecidableEq E] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] in
private theorem valued_zero (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) :
    OrderPrice.valuedCoefficients C (Sum.elim (fun _ => 0) (fun _ => 0)) = C₀ C := by
  funext l
  refine Matrix.ext fun i j => ?_
  rcases l with _ | (_ | _) <;>
      simp [OrderPrice.valuedCoefficients, constantLaurentCoeffs, piPow_zero]

omit [DecidableEq E] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] in
/-- The sign digit gives the coefficients at the costs truncated to their signs. -/
theorem productSignedDigit_signCoeffs (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ)
    (hX : ∀ i, |costX i| < (2 : ℤ) ^ width) (hY : ∀ j, |costY j| < (2 : ℤ) ^ width) :
    productSignedDigit true (fun i => decide (0 ≤ costX i)) (fun j => decide (0 ≤ costY j)) (C₀ C) =
      OrderPrice.valuedCoefficients C (Sum.elim
        (fun i => signedOrderPrefix width 0 (costX i))
            (fun j => signedOrderPrefix width 0 (costY j))) := by
  rw [← valued_zero C, productSignedDigit_valued]
  congr 1
  funext l
  cases l with
  | inl i => simpa only [Sum.elim_inl, mul_zero, zero_add] using signIncrement (hX i)
  | inr j => simpa only [Sum.elim_inr, mul_zero, zero_add] using signIncrement (hY j)

omit [DecidableEq E] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] in
/-- The digit `j` takes the coefficients at the cost prefixes of length `j` to those of length
`j + 1`. -/
theorem productSignedDigit_prefixCoeffs (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    {width j : ℕ} (hj : j < width) (costX : ι → ℤ) (costY : κ → ℤ) :
    productSignedDigit false (fun i => signedOrderBit width j (costX i))
        (fun k => signedOrderBit width j (costY k))
      (OrderPrice.valuedCoefficients C (Sum.elim
        (fun i => signedOrderPrefix width j (costX i))
            (fun k => signedOrderPrefix width j (costY k)))) =
      OrderPrice.valuedCoefficients C (Sum.elim
        (fun i => signedOrderPrefix width (j + 1) (costX i))
            (fun k => signedOrderPrefix width (j + 1) (costY k))) := by
  rw [productSignedDigit_valued]
  congr 1
  funext l
  cases l with
  | inl i => exact prefixIncrement hj (costX i)
  | inr k => exact prefixIncrement hj (costY k)

/-- The signed run preserves zero status. For nonzero outputs it returns the
exact order and normalized fixed product windows at the price requested. -/
theorem run_correct (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ)
    (hCostX : ∀ i, |costX i| < (2 : ℤ) ^ width) (hCostY : ∀ j, |costY j| < (2 : ℤ) ^ width)
    (hC : IsUnit (M.square (C₀ C))) :
    let R := OrderPrice.valuedCoefficients C (Sum.elim costX costY)
    let u₀ : Fin s → Laur E := MNSeries.C ∘ u
    let v₀ : Fin s → Laur E := MNSeries.C ∘ v
    IsUnit (M.square R) ∧ (M.output R u₀ v₀ base = 0 ↔ M.output (C₀ C) u₀ v₀ base = 0) ∧
    ∀ a (state : ProductOrderState ι κ E hX hY (6 * budget)),
        ProductHasOrder (M.output (C₀ C) u₀ v₀) a →
      state.Represents a (M.output (C₀ C) u₀ v₀) →
      ∃ d next, productOrderRun M.TX M.TY M.eX M.eY budget width costX costY state = some next ∧
        ProductHasOrder (M.output R u₀ v₀) d ∧ next.Represents d (M.output R u₀ v₀) := by
  dsimp only
  let u₀ : Fin s → Laur E := MNSeries.C ∘ u
  let v₀ : Fin s → Laur E := MNSeries.C ∘ v
  let P (j : ℕ) := OrderPrice.valuedCoefficients C (Sum.elim
    (fun i => signedOrderPrefix width j (costX i)) (fun k => signedOrderPrefix width j (costY k)))
  let step (state : ProductOrderState ι κ E hX hY (6 * budget)) (j : ℕ) :=
    productOrderBit M.TX M.TY M.eX M.eY budget false
      (fun i => signedOrderBit width j (costX i)) (fun k => signedOrderBit width j (costY k)) state
  have hSign := M.digit_correct (C₀ C) u v true (fun i => decide (0 ≤ costX i))
    (fun j => decide (0 ≤ costY j)) hC
  dsimp only at hSign
  rw [productSignedDigit_signCoeffs C width costX costY hCostX hCostY] at hSign
  have hLoop : ∀ j ≤ width,
      IsUnit (M.square (P j)) ∧ (M.output (P j) u₀ v₀ base = 0 ↔ M.output (P 0) u₀ v₀ base = 0) ∧
      ∀ a (state : ProductOrderState ι κ E hX hY (6 * budget)),
          ProductHasOrder (M.output (P 0) u₀ v₀) a →
        state.Represents a (M.output (P 0) u₀ v₀) →
        ∃ d next, (List.range j).foldlM step state = some next ∧
          ProductHasOrder (M.output (P j) u₀ v₀) d ∧ next.Represents d (M.output (P j) u₀ v₀) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hSign.1, Iff.rfl, fun a state h hRep => ⟨a, state, rfl, h, hRep⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨hUnit, hZero, hRun⟩ := ih (by omega)
      have hNext := M.digit_correct (P j) u v false (fun i => signedOrderBit width j (costX i))
        (fun k => signedOrderBit width j (costY k)) hUnit
      dsimp only at hNext
      have hStep : productSignedDigit false (fun i => signedOrderBit width j (costX i))
          (fun k => signedOrderBit width j (costY k)) (P j) = P (j + 1) :=
        productSignedDigit_prefixCoeffs C (by omega) costX costY
      rw [hStep] at hNext
      refine ⟨hNext.1, hNext.2.1.trans hZero, ?_⟩
      intro a state h hRep
      obtain ⟨midOrder, mid, hMid, hMidOrder, hMidRep⟩ := hRun a state h hRep
      obtain ⟨d, next, hEnd, hD, hDRep⟩ := hNext.2.2 midOrder mid hMidOrder hMidRep
      refine ⟨d, next, ?_, hD, hDRep⟩
      rw [List.range_succ, List.foldlM_append, hMid]
      change (step mid j >>= some) = some next
      rw [show step mid j = some next from hEnd]
      rfl
  have hDone : P width = OrderPrice.valuedCoefficients C (Sum.elim costX costY) := by
    simp only [P, signedOrderPrefix_done]
  have hFull := hLoop width le_rfl
  refine ⟨hDone ▸ hFull.1, ?_, ?_⟩
  · rw [← hDone]
    exact hFull.2.1.trans hSign.2.1
  · intro a state h hRep
    obtain ⟨startOrder, start, hStart, hStartOrder, hStartRep⟩ := hSign.2.2 a state h hRep
    obtain ⟨d, next, hRun, hD, hDRep⟩ := hFull.2.2 startOrder start hStartOrder hStartRep
    refine ⟨d, next, ?_, hDone ▸ hD, hDone ▸ hDRep⟩
    unfold productOrderRun
    rw [hStart]
    exact hRun

end Counting.FixedJoin.ProductScalarModel
