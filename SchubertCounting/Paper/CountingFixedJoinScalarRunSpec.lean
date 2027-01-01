module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarRun
public import SchubertCounting.Paper.CountingFixedJoinDigitLoopSpec
public import SchubertCounting.Paper.CountingFixedJoinDigitFlagsCode
public import SchubertCounting.Paper.CountingFixedJoinScalarOrderCode

/-! # Signed product loop correspondence and accumulator bound -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra LinearProgramming Matrix SkewFields

private theorem successor_word_bound (b : ℕ) : (b : ℤ) + 1 ≤ (2 : ℤ) ^ b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ]
    omega

/-- The allocated signed word holds every order within the digit-loop bound. -/
theorem scalarProductWordWidth_fits (d : ProductJoinCodeShape) (s W : ℕ) (a : ℤ)
    (ha : |a| ≤ 2 * (((2 * d.firstSize * s : ℕ) : ℤ) + 1) * ((2 : ℤ) ^ W - 1)) :
    Fits (scalarProductWordWidth d s W) a := by
  let b := 2 * d.firstSize * s
  have hb : 2 * ((b : ℤ) + 1) ≤ (2 : ℤ) ^ (b + 1) := by
    rw [pow_succ]
    have h := successor_word_bound b
    omega
  have hPos : (0 : ℤ) < 2 ^ W := by positivity
  have hPow : |a| ≤ (2 : ℤ) ^ (W + (b + 1)) := by
    calc
      |a| ≤ 2 * ((b : ℤ) + 1) * ((2 : ℤ) ^ W - 1) := ha
      _ ≤ (2 : ℤ) ^ (b + 1) * ((2 : ℤ) ^ W - 1) :=
        mul_le_mul_of_nonneg_right hb (by omega)
      _ ≤ (2 : ℤ) ^ (b + 1) * (2 : ℤ) ^ W :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      _ = (2 : ℤ) ^ (W + (b + 1)) := by rw [pow_add (2 : ℤ) W (b + 1), mul_comm]
  unfold Fits
  apply hPow.trans_lt (pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) ?_)
  change W + (b + 1) < W + b + 5 - 1
  omega

private theorem double_add_bound (b t : ℕ) (a next : ℤ)
    (ha : |a| ≤ 2 * ((b : ℤ) + 1) * ((2 : ℤ) ^ t - 1))
    (hd : |next - 2 * a| ≤ 2 * ((b : ℤ) + 1)) :
    |next| ≤ 2 * ((b : ℤ) + 1) * ((2 : ℤ) ^ (t + 1) - 1) := by
  let K : ℤ := 2 * ((b : ℤ) + 1)
  have h := abs_add_le (next - 2 * a) (2 * a)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at h
  have h2 := mul_le_mul_of_nonneg_left ha (by decide : (0 : ℤ) ≤ 2)
  calc
    |next| ≤ |next - 2 * a| + 2 * |a| := h
    _ ≤ K + 2 * (K * ((2 : ℤ) ^ t - 1)) := add_le_add hd h2
    _ = K * ((2 : ℤ) ^ (t + 1) - 1) := by rw [pow_succ]; ring

namespace ProductScalarModel

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY h : ℕ} {D S : Type}
  [DivisionRing D] [Field S] [Algebra (F.K z) D]

variable (M : ProductScalarModel (F.K z) D S (Fin l) (Fin r) s hX hY h)

local notation "K" => F.K z
local notation "Coeffs" => Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (Laur K)
local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint (Fin l) × JoinPoint (Fin r))
local notation "budget" => (2 * hX * s)
local notation "shape" => productShapeOf (l := l) (r := r) M.eX M.eY
local notation "State" => ProductOrderState (Fin l) (Fin r) K hX hY (6 * budget)

/-- The single packed digit agrees with its typed transition on every certified input state. -/
def PackedDigitSpec (X Y CX CY : List Bool) (u v : Fin s → K) (U W : ℕ) : Prop :=
  ∀ t < W, ∀ (C : Coeffs) (bitsX : Fin l → Bool) (bitsY : Fin r → Bool) (a : ℤ) (state : State),
    IsUnit (M.square C) →
    ProductHasOrder (M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v)) a →
    state.Represents a (M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v)) →
    (∀ k : Fin (l + 1), (joinDigitFlagsS CX W (t - 1) l (decide (t = 0)))[k.val]?.getD false =
      (finSuccEquiv l k).elim (decide (t = 0)) bitsX) →
    (∀ k : Fin (r + 1), (joinDigitFlagsS CY W (t - 1) r (decide (t = 0)))[k.val]?.getD false =
      (finSuccEquiv r k).elim (decide (t = 0)) bitsY) →
    ∃ next, productOrderBit M.TX M.TY M.eX M.eY budget (decide (t = 0)) bitsX bitsY
        state = some next ∧
      productSignedOrderStepS F z X Y CX CY (productOrderStateCode F U state) shape budget U W t =
        productOrderStateCode F U next

/-- The serialized signed loop returns the exact final state and a signed word
that represents its integer order without wraparound. -/
theorem signedRunS_correct
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) K) (u v : Fin s → K)
    (X Y : List Bool) (width : ℕ) (costX costY : ℕ → ℤ)
    (hCostX : ∀ i : Fin l, Fits (width + 1) (costX i.val))
    (hCostY : ∀ j : Fin r, Fits (width + 1) (costY j.val))
    (hFull : IsUnit (M.square (constantLaurentCoeffs C)))
    (hNonzero : M.output (constantLaurentCoeffs C) (MNSeries.C ∘ u) (MNSeries.C ∘ v) base ≠ 0)
    (hStep : M.PackedDigitSpec F X Y (vecStr (width + 1) costX l) (vecStr (width + 1) costY r)
      u v (scalarProductWordWidth shape s (width + 1)) (width + 1)) :
    let W := width + 1
    let U := scalarProductWordWidth shape s W
    let initial := productOrderInitial C M.TX M.TY M.eX M.eY u v budget
    let R := OrderPrice.valuedCoefficients C (Sum.elim
      (fun i : Fin l => costX i.val) (fun j : Fin r => costY j.val))
    let O := M.output R (MNSeries.C ∘ u) (MNSeries.C ∘ v)
    ∃ (a : ℤ) (next : State),
      productSignedOrderRunS F z X Y (vecStr W costX l) (vecStr W costY r)
          (productTablesCode F initial.table)
        shape budget U W = productOrderStateCode F U next ∧
      ProductHasOrder O a ∧ next.Represents a O ∧ Fits U a := by
  dsimp only
  let W := width + 1
  let U := scalarProductWordWidth shape s W
  let initial := productOrderInitial C M.TX M.TY M.eX M.eY u v budget
  let len := productOrderStateWidth F z shape budget U
  let CX := vecStr W costX l
  let CY := vecStr W costY r
  let step (t : ℕ) (enc : List Bool) :=
    fitTo len (productSignedOrderStepS F z X Y CX CY enc shape budget U W t)
  let A : ℕ → Coeffs := fun
    | 0 => constantLaurentCoeffs C
    | j + 1 => OrderPrice.valuedCoefficients C (Sum.elim
        (fun i : Fin l => signedOrderPrefix width j (costX i.val))
        (fun k : Fin r => signedOrderPrefix width j (costY k.val)))
  let xBit (t : ℕ) (i : Fin l) :=
    if decide (t = 0) then decide (0 ≤ costX i.val) else signedOrderBit width (t - 1) (costX i.val)
  let yBit (t : ℕ) (j : Fin r) :=
    if decide (t = 0) then decide (0 ≤ costY j.val) else signedOrderBit width (t - 1) (costY j.val)
  let O (t : ℕ) := M.output (A t) (MNSeries.C ∘ u) (MNSeries.C ∘ v)
  have hAdvance (t : ℕ) (ht : t < W) :
      productSignedDigit (decide (t = 0)) (xBit t) (yBit t) (A t) = A (t + 1) := by
    cases t with
    | zero =>
      have hx (i : Fin l) : |costX i.val| < (2 : ℤ) ^ width := hCostX i
      have hy (j : Fin r) : |costY j.val| < (2 : ℤ) ^ width := hCostY j
      simpa only [A, xBit, yBit, decide_true, ite_true] using
        productSignedDigit_signCoeffs C width (fun i : Fin l => costX i.val)
            (fun j : Fin r => costY j.val) hx hy
    | succ j =>
      have hj : j < width := by dsimp only [W] at ht; omega
      simpa only [A, xBit, yBit, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false,
        Nat.succ_sub_one] using
        productSignedDigit_prefixCoeffs C hj (fun i : Fin l => costX i.val)
            (fun k : Fin r => costY k.val)
  have hLoop : ∀ t ≤ W, ∃ (a : ℤ) (state : State),
      loopN step t (productOrderStateCode F U initial) = productOrderStateCode F U state ∧
      IsUnit (M.square (A t)) ∧ ProductHasOrder (O t) a ∧ state.Represents a (O t) ∧
      |a| ≤ 2 * ((budget : ℤ) + 1) * ((2 : ℤ) ^ t - 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0, initial, rfl, hFull, M.initial_order C u v hFull hNonzero,
        M.initial_represents C u v hFull, by simp⟩
    | succ t ih =>
      intro ht
      have ht' : t < W := by omega
      obtain ⟨a, state, hEnc, hC, hOrder, hRep, hBound⟩ := ih (by omega)
      have hDigit := M.digit_correct_bound (A t) u v (decide (t = 0)) (xBit t) (yBit t) hC
      dsimp only at hDigit
      rw [hAdvance t ht'] at hDigit
      obtain ⟨a', next, hTyped, hNextOrder, hNextRep, hDelta⟩ := hDigit.2.2 a state hOrder hRep
      have htRead (h : decide (t = 0) = false) : t - 1 < width := by
        have hn : t ≠ 0 := by simpa only [decide_eq_false_iff_not] using h
        dsimp only [W] at ht'
        omega
      have hx := joinDigitFlagsS_read costX hCostX (decide (t = 0)) htRead
      have hy := joinDigitFlagsS_read costY hCostY (decide (t = 0)) htRead
      obtain ⟨packedNext, hTyped', hPacked⟩ := hStep t ht' (A t) (xBit t) (yBit t)
        a state hC hOrder hRep hx hy
      have he := Option.some.inj (hTyped'.symm.trans hTyped)
      refine ⟨a', next, ?_, hDigit.1, hNextOrder, hNextRep,
          double_add_bound budget t a a' hBound hDelta⟩
      rw [loopN_succ, hEnc]
      change fitTo len (productSignedOrderStepS F z X Y CX CY (productOrderStateCode F U state)
        shape budget U W t) = productOrderStateCode F U next
      rw [hPacked, he]
      exact fitTo_of_length (productOrderStateCode_length F M.eX M.eY budget U next)
  have hDone : A W = OrderPrice.valuedCoefficients C (Sum.elim
      (fun i : Fin l => costX i.val) (fun j : Fin r => costY j.val)) := by
    simp only [W, A, signedOrderPrefix_done]
  obtain ⟨a, next, hRun, -, hOrder, hRep, hBound⟩ := hLoop W le_rfl
  dsimp only [O] at hOrder hRep
  rw [hDone] at hOrder hRep
  refine ⟨a, next, ?_, hOrder, hRep, scalarProductWordWidth_fits shape s W a hBound⟩
  change loopN step W (fitTo len (productOrderStateCode F U initial)) =
      productOrderStateCode F U next
  rw [fitTo_of_length (productOrderStateCode_length F M.eX M.eY budget U initial)]
  exact hRun

end ProductScalarModel

end Counting.FixedJoin
