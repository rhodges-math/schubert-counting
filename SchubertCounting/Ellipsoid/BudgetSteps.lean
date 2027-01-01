module

public import SchubertCounting.Ellipsoid.Budget

/-!
# The number of steps suffices

With `H = 2^h`, `R = 2^h`, `|cⱼ| ≤ 2^s` and the parameters of `Ellipsoid.Params`, the run of
`K = runK d h s` steps satisfies the length condition of `Ellipsoid.exact_optimum`
(`Ellipsoid.budget_steps`): every factor is bounded by a power of two, and the `B` halvings of
the determinant outweigh them.

## Main results

* `Ellipsoid.budget_steps`.
-/

@[expose] public section

namespace Ellipsoid

variable {d : ℕ}

/-- `(4d)^d ≤ 2^{d(d + 2)}`. -/
theorem four_mul_pow_le (d : ℕ) : (4 * (d : ℝ)) ^ d ≤ 2 ^ (d * (d + 2)) := by
  have h1 : 4 * (d : ℝ) ≤ 2 ^ (d + 2) := by
    rw [pow_add]; norm_num; linarith [nat_le_two_pow d]
  calc (4 * (d : ℝ)) ^ d ≤ (2 ^ (d + 2)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    _ = 2 ^ (d * (d + 2)) := by rw [← pow_mul, mul_comm]

/-- `(d 4^h)^d ≤ 2^{d(d + 2h)}`. -/
theorem lam₀_pow_le (d h : ℕ) : ((d : ℝ) * (2 ^ h) ^ 2) ^ d ≤ 2 ^ (d * (d + 2 * h)) := by
  have h1 : (d : ℝ) * (2 ^ h) ^ 2 ≤ 2 ^ (d + 2 * h) := by
    have e : ((2 : ℝ) ^ h) ^ 2 = 2 ^ (2 * h) := by rw [← pow_mul, mul_comm]
    rw [e, pow_add]
    exact mul_le_mul_of_nonneg_right (nat_le_two_pow d) (by positivity)
  calc ((d : ℝ) * (2 ^ h) ^ 2) ^ d ≤ (2 ^ (d + 2 * h)) ^ d :=
        pow_le_pow_left₀ (by positivity) h1 d
    _ = 2 ^ (d * (d + 2 * h)) := by rw [← pow_mul, mul_comm]

/-- The ratio `λ = η/(η + 2HL)` of `Ellipsoid.run_finds` is at least `2^{−(5 + 6h + l)}`. -/
theorem lam_ge (h l : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ l) :
    1 / 2 ^ (5 + 6 * h + l) ≤
      roundAcc (2 ^ h) / (roundAcc (2 ^ h) + 2 * ((2 ^ h : ℕ) : ℝ) * L) := by
  set t : ℝ := 2 ^ h
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have hu : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (5 + 6 * h + l) = 32 * t ^ 6 * 2 ^ l := by
    rw [pow_add, pow_add, mul_comm 6 h, pow_mul]; norm_num; rfl
  have heq : roundAcc (2 ^ h) / (roundAcc (2 ^ h) + 2 * ((2 ^ h : ℕ) : ℝ) * L) =
      1 / (1 + 16 * t ^ 6 * L) := by
    unfold roundAcc
    push_cast
    field_simp
    ring
  rw [heq, hpow]
  apply one_div_le_one_div_of_le (by positivity)
  have : (1 : ℝ) ≤ t ^ 6 * 2 ^ l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hu
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) l, pow_pos (by linarith : (0 : ℝ) < t) 6]

/-- **The length condition.** The run of `runK d h s` steps satisfies the hypothesis of
`Ellipsoid.exact_optimum` with `H = R = 2^h`. -/
theorem budget_steps (hd : 2 ≤ d) (h s : ℕ) (c : Fin d → ℤ) (hc : ∀ j, |c j| ≤ 2 ^ s) :
    (4 * d) ^ d * (runFactor d (runK d h s) (parMu d)
        (parEps d (runK d h s) ((d : ℝ) * (2 ^ h) ^ 2)) ((d : ℝ) * (2 ^ h) ^ 2) ^ runK d h s *
        ((d : ℝ) * (2 ^ h) ^ 2) ^ d) <
      (roundAcc (2 ^ h) / (roundAcc (2 ^ h) + 2 * ((2 ^ h : ℕ) : ℝ) *
        ∑ i, |(lexObj (2 ^ h) c i : ℝ)|)) ^ (2 * d) / ((2 ^ h : ℕ) : ℝ) ^ (4 * d) := by
  set l := lexBits d h s
  set B := runB d h s
  set E := 2 * d * (5 + 6 * h + l) + 4 * d * h
  have hlam₀ : (0 : ℝ) < (d : ℝ) * (2 ^ h) ^ 2 := by
    have := two_le_cast hd; positivity
  have hF := runFactor_pow_le hd B hlam₀
  have hK : runK d h s = 2 * (d + 1) * B := rfl
  rw [hK]
  have hB : (2 : ℝ) ^ B = 2 ^ (d * (d + 2)) * 2 ^ (d * (d + 2 * h)) * 2 ^ E * 2 := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    congr 1
    simp only [B, runB, E, l]
    ring
  -- the left side is at most `2^{-(E+1)}`
  have hlhs : (4 * (d : ℝ)) ^ d * (runFactor d (2 * (d + 1) * B) (parMu d)
        (parEps d (2 * (d + 1) * B) ((d : ℝ) * (2 ^ h) ^ 2)) ((d : ℝ) * (2 ^ h) ^ 2) ^
        (2 * (d + 1) * B) * ((d : ℝ) * (2 ^ h) ^ 2) ^ d) ≤ 1 / (2 ^ E * 2) := by
    have hA0 : (0 : ℝ) ≤ (4 * (d : ℝ)) ^ d := by positivity
    have hΛ0 : (0 : ℝ) ≤ ((d : ℝ) * (2 ^ h) ^ 2) ^ d := by positivity
    have hf0 : (0 : ℝ) ≤ (1 / 2) ^ B := by positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hΛ0) hA0).trans ?_
    refine (mul_le_mul (four_mul_pow_le d) (mul_le_mul_of_nonneg_left (lam₀_pow_le d h) hf0)
      (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [div_pow, one_pow, hB]
    field_simp
  -- the right side is at least `2^{-E}`
  have hL0 : (0 : ℝ) ≤ ∑ i, |(lexObj (2 ^ h) c i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hlam := lam_ge h l hL0 (sum_abs_lexObj_le h s c hc)
  have hrhs : 1 / 2 ^ E ≤ (roundAcc (2 ^ h) / (roundAcc (2 ^ h) + 2 * ((2 ^ h : ℕ) : ℝ) *
      ∑ i, |(lexObj (2 ^ h) c i : ℝ)|)) ^ (2 * d) / ((2 ^ h : ℕ) : ℝ) ^ (4 * d) := by
    have h1 : (1 / 2 ^ (5 + 6 * h + l) : ℝ) ^ (2 * d) ≤ _ :=
      pow_le_pow_left₀ (by positivity) hlam (2 * d)
    have h2 : (1 / 2 ^ E : ℝ) = (1 / 2 ^ (5 + 6 * h + l)) ^ (2 * d) /
        ((2 ^ h : ℕ) : ℝ) ^ (4 * d) := by
      push_cast
      rw [one_div_pow, div_div, ← pow_mul, ← pow_mul, ← pow_add]
      congr 2
      simp only [E]; ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hE : (1 : ℝ) / (2 ^ E * 2) < 1 / 2 ^ E := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith [pow_pos (two_pos : (0 : ℝ) < 2) E]
  exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hE hrhs)

end Ellipsoid
