module

public import SchubertCounting.Paper.CountingAnchorPencilCosts

/-!
# The packed costs of a label

On the input of a balanced triple and a label `L` with weight `D = δ`, the readings of
`CountingAnchorPencilCosts` are `λ(W_i)` and `λ(ω_e)`, and they fit the word width `costWidth`.
-/

@[expose] public section

namespace Counting.AnchorPencil

open Complexity LinearProgramming PrimeChart VectorValuation VecVer Finset BruhatIntervals.TypeA

/-- A sum of `N` digits of absolute value at most `C` in radix `β ≥ 1` is at most `N C β^N`. -/
theorem abs_digitSum_le (N : ℕ) (c : ℕ → ℤ) {β C : ℤ} (hβ : 1 ≤ β)
    (hc : ∀ t < N, |c t| ≤ C) :
    |∑ t ∈ range N, c t * β ^ (N - 1 - t)| ≤ N * (C * β ^ N) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ t ∈ range N, |c t * β ^ (N - 1 - t)| ≤ C * β ^ N := fun t ht => by
    have hβ0 : (0 : ℤ) ≤ β := by omega
    rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]
    exact mul_le_mul (hc t (mem_range.1 ht)) (pow_le_pow_right₀ hβ (by omega))
      (pow_nonneg hβ0 _) ((abs_nonneg _).trans (hc t (mem_range.1 ht)))
  refine (sum_le_sum h).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- The radix is at least one. -/
theorem one_le_radixOf (y : List Bool) (m : ℕ) : 1 ≤ radixOf y m := by
  unfold radixOf digitBoundOf
  have : (0 : ℤ) ≤ 2 * (m : ℤ) * 2 ^ digitBits (nOf y) := by positivity
  omega

/-- The radix is at most `2 ^ (digitBits n + m + 3)`. -/
theorem radixOf_le (y : List Bool) (m : ℕ) :
    radixOf y m ≤ 2 ^ (digitBits (nOf y) + m + 3) := by
  unfold radixOf digitBoundOf
  set B := digitBits (nOf y)
  have hm : (m : ℤ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hp : (1 : ℤ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
  calc 2 * (2 * (m : ℤ) * 2 ^ B) + 1 ≤ 4 * ((m : ℤ) + 1) * 2 ^ B := by nlinarith
    _ ≤ 4 * 2 ^ m * 2 ^ B := by gcongr
    _ = 2 ^ (B + m + 2) := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ (B + m + 3) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- A digit sum with digits bounded by `2^B`, in a radix `β ≤ 2^K`, fits any width `V` with
`N + B + N K < V - 1`. -/
theorem fits_digitSum (N B K V : ℕ) (c : ℕ → ℤ) {β : ℤ} (hβ1 : 1 ≤ β) (hβ : β ≤ 2 ^ K)
    (hc : ∀ t < N, |c t| ≤ 2 ^ B) (hV : N + (B + N * K) < V - 1) :
    Fits V (∑ t ∈ range N, c t * β ^ (N - 1 - t)) := by
  have h := abs_digitSum_le N c hβ1 hc
  have hβN : β ^ N ≤ (2 : ℤ) ^ (N * K) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by omega) hβ N
  have hN : (N : ℤ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
  have hβ0 : (0 : ℤ) ≤ β ^ N := pow_nonneg (by omega) N
  have hb : (N : ℤ) * (2 ^ B * β ^ N) ≤ 2 ^ N * (2 ^ B * 2 ^ (N * K)) :=
    mul_le_mul hN (mul_le_mul_of_nonneg_left hβN (by positivity)) (by positivity)
      (by positivity)
  have he : (2 : ℤ) ^ N * (2 ^ B * 2 ^ (N * K)) = 2 ^ (N + (B + N * K)) := by
    rw [pow_add, pow_add]
  unfold Fits
  exact lt_of_le_of_lt (h.trans (hb.trans he.le)) (pow_lt_pow_right₀ (by norm_num) hV)

/-- The width bound used for the packed costs. -/
theorem costWidth_bound (y : List Bool) (m : ℕ) {V : ℕ} (hV : costWidth y m ≤ V) :
    numLower (nOf y) + (digitBits (nOf y) + numLower (nOf y) * (digitBits (nOf y) + m + 3)) <
      V - 1 := by
  unfold costWidth at hV
  omega

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w))

local notation "Y" => primeIn u v w j E 0
local notation "L" => Label.ofData j E

include hn hb hu hv hL

/-- The weight read is `D = δ`. -/
theorem weightRead_primeIn : weightRead Y = (L).weight :=
  let h := expMatRead_primeIn u v w hn hb hu hv j E hL 0
  (weight_inv_of_matrix h.1 h.2 hL).1

end Counting.AnchorPencil
