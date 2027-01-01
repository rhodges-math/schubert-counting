
module

public import SchubertCounting.Paper.CountingFixedJoinSignedCosts
public import SchubertCounting.LinearProgramming.Vectors.Blocks

/-! # Direct reads of the two's-complement costs in the signed bit loop -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity LinearProgramming

/-- For ordinary digits, read the remaining magnitude positions from high to low.
The extra leading position contains the sign. -/
def orderCostOrdinaryS (x : List Bool) (t : ℕ) : Bool :=
  x[x.length - (t + 2)]?.getD false

/-- The ordinary cost bit is a polynomial-time predicate. -/
theorem orderCostOrdinaryS_pred {X : List Bool → List Bool} {T : List Bool → ℕ}
    (hX : X ∈ FP) (hT : UnaryFn T) :
    FPPred fun q => orderCostOrdinaryS (X q) (T q) = true :=
  FPPred.of_flag (getBit_mem_FP hX ((UnaryFn.length hX).sub (hT.add (UnaryFn.const 2))))

private theorem residue_bit {W j : ℕ} (h : j < W) (c : ℤ) :
    ((residue W c / 2 ^ j % 2 : ℕ) : ℤ) = (c / 2 ^ j) % 2 := by
  push_cast
  rw [residue_cast]
  let q : ℤ := 2 ^ (W - (j + 1)) * (c / 2 ^ W)
  have hp : (2 : ℤ) ^ W * (c / 2 ^ W) = (2 * q) * 2 ^ j := by
    have hpow : (2 : ℤ) ^ W = 2 ^ j * 2 * 2 ^ (W - (j + 1)) := by
      conv_lhs => rw [show W = j + 1 + (W - (j + 1)) by omega, pow_add, pow_succ]
    conv_lhs => enter [1]; rw [hpow]
    dsimp only [q]
    ring
  have hr := Int.emod_add_mul_ediv c (2 ^ W)
  rw [hp] at hr
  have he : c % 2 ^ W = c - (2 * q) * 2 ^ j := by omega
  rw [he, Int.sub_mul_ediv_right _ _ (by positivity)]
  simp [Int.sub_emod]

/-- On a cost word, the ordinary cost bit is the signed order bit. -/
theorem orderCostOrdinaryS_word {W t : ℕ} (ht : t < W) (c : ℤ) :
    orderCostOrdinaryS (word (W + 1) c) t = signedOrderBit W t c := by
  let j := W + 1 - (t + 2)
  have hj : j < W + 1 := by dsimp [j]; omega
  have hj' : j = W - (t + 1) := by dsimp [j]; omega
  unfold orderCostOrdinaryS
  rw [length_word]
  change ((word (W + 1) c)[j]?).getD false = _
  rw [word, toBitsLE_eq_map_range, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some, signedOrderBit, signedOrderPrefix, ← hj']
  have hl := residue_bit hj c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hd
    rw [← hl, hd]
    rfl
  · intro hd
    exact_mod_cast hl.trans hd

/-- Read a bit of a packed list of costs. Index zero is the constant term,
which participates exactly at the sign step. -/
def orderCostBitS (A : List Bool) (W t j : ℕ) (signStep : Bool) : Bool :=
  if j = 0 then signStep
  else
    let x := blockOf W A (j - 1)
    if signStep then !msb x else orderCostOrdinaryS x t

/-- The cost bit is a polynomial-time predicate. -/
theorem orderCostBitS_pred {A : List Bool → List Bool} {W T J : List Bool → ℕ}
    {S : List Bool → Bool} (hA : A ∈ FP) (hW : UnaryFn W) (hT : UnaryFn T) (hJ : UnaryFn J)
    (hS : FPPred fun q => S q = true) :
    FPPred fun q => orderCostBitS (A q) (W q) (T q) (J q) (S q) = true := by
  have hX := blockOf_mem_FP hW hA (hJ.sub (UnaryFn.const 1))
  have hZ := FPPred.eq hJ (UnaryFn.const 0)
  have hNeg := FPPred.of_flag (msb_mem_FP hX)
  have hBit := orderCostOrdinaryS_pred hX hT
  exact ((hZ.and hS).or (hZ.not.and ((hS.and hNeg.not).or (hS.not.and hBit)))).of_iff
    (fun q => by
      cases S q <;> by_cases hj : J q = 0 <;> simp [orderCostBitS, hj])

/-- At index zero the cost bit is the sign bit. -/
theorem orderCostBitS_zero (A : List Bool) (W t : ℕ) (sgn : Bool) :
    orderCostBitS A W t 0 sgn = sgn := rfl

/-- At index `i + 1` the cost bit is read from cost `i`. -/
theorem orderCostBitS_succ {W t i l : ℕ} (cost : ℕ → ℤ) (hi : i < l)
    (hf : Fits (W + 1) (cost i)) (ht : t < W) (sgn : Bool) :
    orderCostBitS (vecStr (W + 1) cost l) (W + 1) t (i + 1) sgn =
      if sgn then decide (0 ≤ cost i) else signedOrderBit W t (cost i) := by
  simp only [orderCostBitS, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [blockOf_vecStr hi]
  cases sgn
  · simp [orderCostOrdinaryS_word ht]
  · rw [ite_eq_left rfl, msb_word hf]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt, ite_true]

end Counting.FixedJoin
