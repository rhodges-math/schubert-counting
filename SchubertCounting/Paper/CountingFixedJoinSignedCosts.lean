module

public import SchubertCounting.Paper.CountingOrderPriceLaurCoeff
public import SchubertCounting.Paper.CountingDigitsReturn

/-! # The sign step and binary prefixes in the two-list order algorithm -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

/-- The sign-extended prefix after reading the sign and `t` ordinary bits. -/
def signedOrderPrefix (width t : ℕ) (cost : ℤ) : ℤ :=
  cost / (2 : ℤ) ^ (width - t)

/-- One successive ordinary bit of a signed cost. -/
def signedOrderBit (width t : ℕ) (cost : ℤ) : Bool :=
  decide (signedOrderPrefix width (t + 1) cost % 2 = 1)

/-- The initial signed prefix is minus one exactly for a negative cost. -/
theorem signedOrderPrefix_sign {width : ℕ} {cost : ℤ} (h : |cost| < (2 : ℤ) ^ width) :
    signedOrderPrefix width 0 cost = if cost < 0 then -1 else 0 := by
  rw [signedOrderPrefix, Nat.sub_zero]
  have hb := abs_lt.mp h
  split_ifs with hc
  · exact Int.ediv_eq_neg_one_of_neg_of_le hc (by linarith [hb.1])
  · exact Int.ediv_eq_zero_of_lt (le_of_not_gt hc) hb.2

/-- The prefix of full width is the cost itself. -/
@[simp] theorem signedOrderPrefix_done (width : ℕ) (cost : ℤ) :
    signedOrderPrefix width width cost = cost := by
  simp [signedOrderPrefix]

/-- After the sign has been set, each bit performs the usual doubling and addition. -/
theorem signedOrderPrefix_step {width t : ℕ} (ht : t < width) (cost : ℤ) :
    signedOrderPrefix width (t + 1) cost =
      2 * signedOrderPrefix width t cost + if signedOrderBit width t cost then 1 else 0 := by
  have h := Int.ediv_ediv_of_nonneg (x := cost) (y := (2 : ℤ) ^ (width - (t + 1)))
    (z := 2) (by positivity)
  rw [← pow_succ, show width - (t + 1) + 1 = width - t by omega] at h
  change signedOrderPrefix width (t + 1) cost / 2 = signedOrderPrefix width t cost at h
  let q := signedOrderPrefix width (t + 1) cost
  change q / 2 = signedOrderPrefix width t cost at h
  change q = 2 * signedOrderPrefix width t cost + if decide (q % 2 = 1) then 1 else 0
  have hmod := Int.emod_add_mul_ediv q 2
  have hlow := Int.emod_nonneg q (by decide : (2 : ℤ) ≠ 0)
  have hhigh := Int.emod_lt_of_pos q (by decide : (0 : ℤ) < 2)
  by_cases hd : q % 2 = 1 <;> simp only [hd, decide_true, decide_false,
    Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- The sign step for one list decrements its negative-cost letters. -/
def signDecrement {ι : Type*} (active : ι → Bool) (cost : ι → ℤ) (i : ι) : ℤ :=
  if active i = true ∧ cost i < 0 then -1 else 0

/-- Add one to the complementary letters, including the constant coefficient. -/
def signUpdateBit {ι : Type*} (active : ι → Bool) (cost : ι → ℤ) : Option ι → Bool
  | none => true
  | some i => decide (signDecrement active cost i = 0)

/-- The exponent of the sign update is one plus the decrement. -/
theorem signUpdateBit_exponent {ι : Type*} (active : ι → Bool) (cost : ι → ℤ) (j : Option ι) :
    (if signUpdateBit active cost j then (1 : ℤ) else 0) = 1 +
        j.elim 0 (signDecrement active cost) := by
  cases j with
  | none => rfl
  | some i => by_cases hi : active i = true ∧ cost i < 0 <;> simp [signUpdateBit, signDecrement, hi]

end Counting.FixedJoin
