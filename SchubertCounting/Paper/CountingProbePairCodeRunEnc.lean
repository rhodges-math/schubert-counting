module

public import SchubertCounting.Paper.CountingProbePairCodeRun
public import SchubertCounting.Paper.CountingProbePairCodeInitEnc
public import SchubertCounting.Paper.CountingProbePairCodeInitFP
public import SchubertCounting.Paper.CountingFixedJoinDetBinarySpec

/-!
# The run for one block on codes computes `tblRun`

* `runFlagsS_eq`: the coded bits of iteration `t ≤ W` are `tblFlag m W t a` for the exponents
  `a_i` read from the words of width `W`.
* `runS_enc`: **the coded run is the code of `tblRun`** started from the block of the computed
  inverse.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

variable {F : FieldCode} {z : List Bool}

/-- The exponents read from a word of `m` exponents of width `W`. -/
def costsOf (C : List Bool) (W : ℕ) (i : ℕ) : ℤ := wordInt (blockOf W C i)

/-- **The coded bits of iteration `t ≤ W`** are `tblFlag m W t` of the exponents. -/
theorem runFlagsS_eq (C : List Bool) (m W t : ℕ) (ht : t ≤ W) :
    bitAt (runFlagsS C m W t) = tblFlag m W t (costsOf C W) := by
  funext i
  unfold bitAt runFlagsS joinDigitFlagsS tblFlag
  rw [List.getElem?_map]
  by_cases hm : m < i
  · rw [List.getElem?_eq_none (by simp; omega), ite_eq_left hm]
    rfl
  · rw [List.getElem?_range (by omega), ite_eq_right hm]
    simp only [Option.map_some, Option.getD_some]
    rcases i with _ | i
    · rfl
    · have hi : i < m := by omega
      have hf : Fits (W + 1) (costsOf C W i) := by
        have := productDetCost_fits_extra (blockOf W C i)
        rwa [length_blockOf] at this
      have hvec : productDetCostExtendS C W 0 m = vecStr (W + 1) (costsOf C W) m := by
        simp only [productDetCostExtendS, Nat.zero_add]
        rfl
      rw [hvec, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [orderCostBitS, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
          decide_true, ite_true]
        rw [blockOf_vecStr hi, msb_word hf]
        cases h : decide (costsOf C W i < 0) <;> simp_all
      · rw [orderCostBitS_succ _ hi hf (by omega), ite_eq_right ht0]
        simp [ht0]

variable {t p q : ℕ}

local notation "PI" => pairIdx t p q

/-- **The coded run for one block is the code of `tblRun`**, from the block `(r, c)` of the
coded matrix `M`, with the exponents read from the words `CX`, `CY` of width `W`. -/
theorem runS_enc {mX mY : ℕ} (hX hY b U W : ℕ) (SX : Fin mX → Matrix (Fin p) (Fin p) (F.K z))
    (SY : Fin mY → Matrix (Fin q) (Fin q) (F.K z)) (CX CY : List Bool)
    (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) (F.K z)) (r c : Fin t) :
    runS F z (FPNormRank.subCode F z mX p SX) (FPNormRank.subCode F z mY q SY) CX CY
        (congruenceMatrixCode PI PI M) mX mY hX hY b p q U W t r c =
      tblStateCode F z U (tblRun hX hY b W SX SY (costsOf CX W) (costsOf CY W)
        (initBlock M r c)) := by
  unfold runS tblRun
  rw [initWindowS_enc]
  change loopN _ (W + 1) (tblStateCode F z U (0, initWindow (initBlock M r c) (6 * b))) = _
  refine loopN_semiconj (tblStateCode F z U) _ _ _ (W + 1) fun i hi => ?_
  unfold runStepS
  rw [tblIterS_enc, runFlagsS_eq CX mX W i (by omega), runFlagsS_eq CY mY W i (by omega)]
  refine fitTo_of_length ?_
  simp only [tblStateCode, List.length_append, length_word, coeffWindowCode_length,
    coeffTableWidth, runStateLen]

end Counting.ProbePair
