module

public import SchubertCounting.Paper.CountingPrimeCost

/-!
# Bit bounds for the integer costs

The bounds on Cramer's-rule digits give bit budgets for the radix and for both cost vectors.
-/

@[expose] public section

namespace Counting

/-- Bit budget for the largest scaled value or weight digit. -/
def digitBits (n : ℕ) : ℕ := 1 + (numLower n + 1) * (2 * numLower n + 1)

/-- Bit budget for the comparison radix. -/
def radixBits (n s : ℕ) : ℕ := 3 + numLower n + costRange n s + digitBits n

/-- Bit budget for a vector of scaled digits read in the comparison radix. -/
def costBits (n s : ℕ) : ℕ := numLower n + digitBits n + numLower n * radixBits n s

variable {n d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}

private theorem natCast_le_two_pow (k : ℕ) : (k : ℤ) ≤ (2 : ℤ) ^ k := by
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

private theorem digitBound_le_pow (n : ℕ) : digitBound n ≤ (2 : ℤ) ^ digitBits n := by
  have hN : (numLower n : ℤ) ≤ (2 : ℤ) ^ (numLower n + 1) :=
    (natCast_le_two_pow _).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  unfold digitBound digitBits
  calc
    2 * (numLower n : ℤ) ^ (2 * numLower n + 1)
        ≤ 2 * ((2 : ℤ) ^ (numLower n + 1)) ^ (2 * numLower n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Int.natCast_nonneg _) hN _) (by norm_num)
    _ = _ := by rw [← pow_mul, pow_add (2 : ℤ) 1, pow_one]

/-- The scaled value coordinate is the integer recorded by `valDigit`. -/
theorem valDigit_cast (hL : L.IsLabel z) (hn : 0 < n) (i : Fin d) (t : Fin (numLower n)) :
    (valDigit L i t : ℚ) = (L.weight : ℚ) * L.values stdWeight i t := by
  obtain ⟨c, hc, -⟩ := intDigits_values hL hn i t
  rw [Int.cast_natCast] at hc
  rw [valDigit, hc, Int.floor_intCast]

/-- All scaled digits and the lower bound `1` fit within the digit budget. -/
theorem digitMax_le_pow (hL : L.IsLabel z) (hn : 0 < n) : digitMax L ≤ 2 ^ digitBits n := by
  unfold digitMax digitSup
  refine max_le Nat.one_le_two_pow (max_le ?_ ?_)
  · exact_mod_cast (weight_le_digitBound hL hn).trans (digitBound_le_pow n)
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨c, hc, hcD⟩ := intDigits_values hL hn p.1 p.2
    have h : valDigit L p.1 p.2 = c := Int.cast_injective (α := ℚ)
      ((valDigit_cast hL hn p.1 p.2).trans (by simpa only [Int.cast_natCast] using hc))
    rw [h]
    have hD := hcD.trans (digitBound_le_pow n)
    rw [Int.abs_eq_natAbs] at hD
    exact_mod_cast hD

/-- The radix is at least one. -/
theorem one_le_costRadix (s : ℕ) (L : Label n d) : 1 ≤ costRadix s L := by
  have h : (0 : ℤ) ≤ 2 * numLower n * costRange n s * digitMax L := by positivity
  unfold costRadix
  omega

/-- The comparison radix fits within the radix budget. -/
theorem costRadix_le_pow (s : ℕ) (hL : L.IsLabel z) (hn : 0 < n) :
    costRadix s L ≤ 2 ^ radixBits n s := by
  have hN : (1 : ℤ) ≤ numLower n := by exact_mod_cast one_le_numLower hn
  have hRange : (1 : ℤ) ≤ costRange n s := by
    unfold costRange
    have h : 0 < 20 * (s + 1) * (n + 1) ^ 4 := by positivity
    exact_mod_cast (show 1 ≤ 20 * (s + 1) * (n + 1) ^ 4 from h)
  have hC : (1 : ℤ) ≤ digitMax L := by exact_mod_cast one_le_digitMax (L := L)
  have hA : (1 : ℤ) ≤ (numLower n : ℤ) * costRange n s * digitMax L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hRange) hC
  have hb : (digitMax L : ℤ) ≤ 2 ^ digitBits n := by exact_mod_cast digitMax_le_pow hL hn
  calc
    costRadix s L ≤ 8 * (numLower n : ℤ) * costRange n s * digitMax L := by
      unfold costRadix
      linarith only [hA]
    _ ≤ 8 * (2 : ℤ) ^ numLower n * (2 : ℤ) ^ costRange n s * (2 : ℤ) ^ digitBits n := by
      gcongr
      · exact natCast_le_two_pow _
      · exact natCast_le_two_pow _
    _ = 2 ^ radixBits n s := by rw [radixBits, pow_add, pow_add, pow_add]; norm_num

/-- The cost of a parameter is its vector of integer value digits read in the radix. -/
theorem qCost_eq_sum (s : ℕ) (hL : L.IsLabel z) (hn : 0 < n) (i : Fin d) :
    qCost s L i = ∑ t : Fin (numLower n),
      valDigit L i t * costRadix s L ^ (numLower n - 1 - t.val) := by
  apply Int.cast_injective (α := ℚ)
  rw [qCost_cast s hL hn i, radixRead_apply, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Int.cast_mul, Int.cast_pow, valDigit_cast hL hn, mul_assoc]

/-- The integer weight digits are the column indicators scaled by the label determinant. -/
theorem tCost_eq_sum (s : ℕ) (L : Label n d) (e : LowerPos n) :
    tCost s L e = ∑ t : Fin (numLower n),
      (if (LowerPos.col (coordIso n t)).val = e.col.val ∧
          (LowerPos.row (coordIso n t)).val ≤ e.row.val then (L.weight : ℤ) else 0) *
        costRadix s L ^ (numLower n - 1 - t.val) := by
  apply Int.cast_injective (α := ℚ)
  rw [tCost_cast s e, radixRead_apply, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [stdWeight, colInd, Int.cast_mul, Int.cast_pow]
  split_ifs <;> simp

private theorem abs_costSum_le (s : ℕ) (hL : L.IsLabel z) (hn : 0 < n)
    (v : Fin (numLower n) → ℤ) (hv : ∀ t, |v t| ≤ digitMax L) :
    |∑ t, v t * costRadix s L ^ (numLower n - 1 - t.val)| ≤ (2 : ℤ) ^ costBits n s := by
  have hR1 := one_le_costRadix s L
  have hR0 : 0 ≤ costRadix s L := zero_le_one.trans hR1
  have hd : (digitMax L : ℤ) ≤ (2 : ℤ) ^ digitBits n := by
    exact_mod_cast digitMax_le_pow hL hn
  have hpow (t : Fin (numLower n)) :
      costRadix s L ^ (numLower n - 1 - t.val) ≤ ((2 : ℤ) ^ radixBits n s) ^ numLower n := by
    calc
      costRadix s L ^ (numLower n - 1 - t.val) ≤ costRadix s L ^ numLower n :=
        pow_le_pow_right₀ hR1 ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
      _ ≤ _ := pow_le_pow_left₀ hR0 (costRadix_le_pow s hL hn) _
  calc
    |∑ t, v t * costRadix s L ^ (numLower n - 1 - t.val)|
        ≤ ∑ t, |v t * costRadix s L ^ (numLower n - 1 - t.val)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin (numLower n),
        (2 : ℤ) ^ digitBits n * ((2 : ℤ) ^ radixBits n s) ^ numLower n := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hR0 _)]
      exact mul_le_mul ((hv t).trans hd) (hpow t) (pow_nonneg hR0 _) (by positivity)
    _ = (numLower n : ℤ) * ((2 : ℤ) ^ digitBits n * ((2 : ℤ) ^ radixBits n s) ^ numLower n) := by
      simp
    _ ≤ (2 : ℤ) ^ numLower n * ((2 : ℤ) ^ digitBits n * ((2 : ℤ) ^ radixBits n s) ^ numLower n) :=
      mul_le_mul_of_nonneg_right (natCast_le_two_pow _) (by positivity)
    _ = (2 : ℤ) ^ costBits n s := by
      rw [costBits, pow_add, pow_add, ← pow_mul, Nat.mul_comm (radixBits n s)]
      ac_rfl

end Counting
