module

public import SchubertCounting.Ellipsoid.Params
public import SchubertCounting.Ellipsoid.Lex
public import SchubertCounting.Ellipsoid.Optimum

/-!
# The budget of the dyadic ellipsoid method

The number of steps and the precision of the dyadic run, as functions of the dimension `d`, the
exponent `h` of the bound `H = 2^h` on vertices (`H ≥ (d m U²)^d`, and `P ⊆ [−H, H]^d`), and the
exponent `s` of a bound `2^s` on the objective:

* `l = (2h + 3) d + s + 1` bounds the perturbed objective: `Σ |c'ᵢ| ≤ 2^l`
  (`Ellipsoid.sum_abs_lexObj_le`);
* `B = d(d + 2) + d(d + 2h) + 4dh + 2d(5 + 6h + l) + 1` halvings of the determinant, reached
  after `K = 2(d + 1) B` steps (`Ellipsoid.budget_steps`);
* the precision `p = K + 3d + 7` makes the rounding errors small enough
  (`Ellipsoid.budget_eps`, `Ellipsoid.budget_delta`).

All of them are polynomial in `d`, `h` and `s`.

## Main definitions

* `Ellipsoid.lexBits`, `Ellipsoid.runB`, `Ellipsoid.runK`, `Ellipsoid.prec`.
-/

@[expose] public section

namespace Ellipsoid

variable {d : ℕ}

/-- The exponent `l = (2h + 3) d + s + 1` of the bound on the perturbed objective. -/
def lexBits (d h s : ℕ) : ℕ := (2 * h + 3) * d + s + 1

/-- The number `B` of halvings of the determinant. -/
def runB (d h s : ℕ) : ℕ :=
  d * (d + 2) + d * (d + 2 * h) + 4 * d * h + 2 * d * (5 + 6 * h + lexBits d h s) + 1

/-- The number `K = 2(d + 1) B` of steps. -/
def runK (d h s : ℕ) : ℕ := 2 * (d + 1) * runB d h s

/-- The precision `p = K + 3d + 7`. -/
def prec (d h s : ℕ) : ℕ := runK d h s + 3 * d + 7

/-- A natural number is at most `2^n`. -/
theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- The ratio `(d/(d + 1))²` is at least `1/4`. -/
theorem quarter_le_lamRatio (hd : 1 ≤ d) : 1 / 4 ≤ lamRatio d := by
  unfold lamRatio
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (1 : ℝ) / 2 ≤ (d : ℝ) / (d + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  nlinarith

/-- A lower bound for the form bound after `K + 1` steps. -/
theorem lam_lower (hd : 2 ≤ d) (K h : ℕ) :
    (1 / 4 : ℝ) ^ (K + 1) ≤ lamRatio d * (lamRatio d ^ K * ((d : ℝ) * (2 ^ h) ^ 2)) := by
  have hq := quarter_le_lamRatio (d := d) (by omega)
  have h1 : (1 : ℝ) ≤ (d : ℝ) * (2 ^ h) ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have : (1 : ℝ) ≤ (2 ^ h) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    nlinarith
  calc (1 / 4 : ℝ) ^ (K + 1) = 1 / 4 * ((1 / 4) ^ K * 1) := by ring
    _ ≤ lamRatio d * (lamRatio d ^ K * ((d : ℝ) * (2 ^ h) ^ 2)) := by
        gcongr

/-- **The entry error is small enough.** -/
theorem budget_eps (hd : 2 ≤ d) (h s : ℕ) :
    1 / 4 ^ prec d h s ≤ parEps d (runK d h s) ((d : ℝ) * (2 ^ h) ^ 2) := by
  set K := runK d h s
  have hl := lam_lower hd K h
  have hD : (2 : ℝ) ≤ d := two_le_cast hd
  have hdp : (d : ℝ) ≤ 2 ^ d := nat_le_two_pow d
  have hd1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hpow : (4 : ℝ) ^ prec d h s = 4 ^ (K + 1) * (16 * (4 ^ d * 4 ^ d) * 4 ^ (d + 4)) := by
    rw [show prec d h s = (K + 1) + 2 + (d + d) + (d + 4) by simp only [prec, K]; omega,
      pow_add, pow_add, pow_add, pow_add, pow_add]
    norm_num
    ring
  have h4d : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  unfold parEps
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, hpow]
  have hb : 16 * (d : ℝ) ^ 2 * (d + 1) ≤ 16 * (4 ^ d * 4 ^ d) * 4 ^ (d + 4) := by
    rw [h4d]
    have : (2 : ℝ) ^ d ≤ 4 ^ (d + 4) := by
      calc (2 : ℝ) ^ d ≤ 4 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
        _ ≤ 4 ^ (d + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (d : ℝ) ^ 2 ≤ 2 ^ d * 2 ^ d * (2 ^ d * 2 ^ d) := by
      have : (0 : ℝ) ≤ d := by positivity
      have h22 : (1 : ℝ) ≤ 2 ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      nlinarith
    have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
    nlinarith
  have h14 : (1 / 4 : ℝ) ^ (K + 1) * 4 ^ (K + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 4 ^ (K + 1) := by positivity
  have hΛ : 1 ≤ lamRatio d * (lamRatio d ^ K * ((d : ℝ) * (2 ^ h) ^ 2)) * 4 ^ (K + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hl hpos.le]
  have hZ : (0 : ℝ) ≤ 16 * (4 ^ d * 4 ^ d) * 4 ^ (d + 4) := by positivity
  calc 16 * (d : ℝ) ^ 2 * (d + 1) ≤ 1 * (16 * (4 ^ d * 4 ^ d) * 4 ^ (d + 4)) := by linarith
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hΛ hZ
        linarith

/-- `4^n = 2^{2n}` in the reals. -/
theorem four_pow (n : ℕ) : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num

/-- **The centre error is small enough.** -/
theorem budget_delta (hd : 2 ≤ d) (h s : ℕ) :
    (d : ℝ) / 4 ^ prec d h s ≤ parDelta d ^ 2 *
      (lamRatio d * (lamRatio d ^ runK d h s * ((d : ℝ) * (2 ^ h) ^ 2))) := by
  set K := runK d h s
  set Λ := lamRatio d * (lamRatio d ^ K * ((d : ℝ) * (2 ^ h) ^ 2))
  have hl : (1 / 4 : ℝ) ^ (K + 1) ≤ Λ := lam_lower hd K h
  have hD : (2 : ℝ) ≤ d := two_le_cast hd
  have hdp : (d : ℝ) ≤ 2 ^ d := nat_le_two_pow d
  have hd1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hpow : (4 : ℝ) ^ prec d h s = 4 ^ (K + 1) * (4096 * ((2 ^ d) ^ 3 * (2 ^ d) ^ 3)) := by
    have e1 : ((2 : ℝ) ^ d) ^ 3 * (2 ^ d) ^ 3 = 2 ^ (6 * d) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e1, four_pow, four_pow, show 2 * prec d h s = 2 * (K + 1) + 12 + 6 * d by
      simp only [prec, K]; omega, pow_add, pow_add]
    norm_num
    ring
  have hpos : (0 : ℝ) < 4 ^ (K + 1) := by positivity
  have hΛ : 1 ≤ Λ * 4 ^ (K + 1) := by
    have h14 : (1 / 4 : ℝ) ^ (K + 1) * 4 ^ (K + 1) = 1 := by rw [← mul_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hl hpos.le]
  have hb : (d : ℝ) * (64 * d * (d + 1)) ^ 2 ≤ 4096 * ((2 ^ d) ^ 3 * (2 ^ d) ^ 3) := by
    have h0 : (0 : ℝ) ≤ d := by positivity
    have e1 : (d : ℝ) ^ 3 ≤ (2 ^ d) ^ 3 := pow_le_pow_left₀ h0 hdp 3
    have e2 : ((d : ℝ) + 1) ^ 2 ≤ (2 ^ d) ^ 2 :=
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) hd1 2
    have e3 : ((2 : ℝ) ^ d) ^ 2 ≤ (2 ^ d) ^ 3 :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by norm_num)
    have : (d : ℝ) * (64 * d * (d + 1)) ^ 2 = 4096 * (d ^ 3 * (d + 1) ^ 2) := by ring
    rw [this]
    have : (d : ℝ) ^ 3 * (d + 1) ^ 2 ≤ (2 ^ d) ^ 3 * (2 ^ d) ^ 3 :=
      mul_le_mul e1 (e2.trans e3) (by positivity) (by positivity)
    linarith
  have hZ0 : (0 : ℝ) < (64 * d * (d + 1)) ^ 2 := by positivity
  have hpar : parDelta d ^ 2 * Λ = Λ / (64 * d * (d + 1)) ^ 2 := by
    unfold parDelta parX
    have : (d : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hpar, div_le_div_iff₀ (by positivity) hZ0, hpow]
  have hW : (0 : ℝ) ≤ 4096 * ((2 ^ d) ^ 3 * (2 ^ d) ^ 3) := by positivity
  calc (d : ℝ) * (64 * d * (d + 1)) ^ 2 ≤ 1 * (4096 * ((2 ^ d) ^ 3 * (2 ^ d) ^ 3)) := by linarith
    _ ≤ Λ * 4 ^ (K + 1) * (4096 * ((2 ^ d) ^ 3 * (2 ^ d) ^ 3)) :=
        mul_le_mul_of_nonneg_right hΛ hW
    _ = _ := by ring

/-- **The perturbed objective is bounded.** If `|cⱼ| ≤ 2^s` then `Σ |c'ᵢ| ≤ 2^l` for
`c' = lexObj (2^h) c`. -/
theorem sum_abs_lexObj_le (h s : ℕ) (c : Fin d → ℤ) (hc : ∀ j, |c j| ≤ 2 ^ s) :
    ∑ i, |(lexObj (2 ^ h) c i : ℝ)| ≤ 2 ^ lexBits d h s := by
  set T : ℤ := 2 * ((2 ^ h : ℕ) : ℤ) ^ 2 + 1
  have hT1 : 1 ≤ T := by simp only [T]; nlinarith [sq_nonneg (((2 ^ h : ℕ) : ℤ))]
  have hT : T ≤ 2 ^ (2 * h + 2) := by
    simp only [T]; push_cast
    rw [show (2 : ℤ) ^ (2 * h + 2) = 4 * (2 ^ h) ^ 2 by ring]
    nlinarith [one_le_pow₀ (M₀ := ℤ) (a := 2) (n := h) (by norm_num)]
  have hTd : T ^ d ≤ 2 ^ ((2 * h + 2) * d) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by omega) hT d
  have hT0 : 0 < T := by omega
  have hi : ∀ i : Fin d, |lexObj (2 ^ h) c i| ≤ 2 ^ ((2 * h + 2) * d + s + 1) := fun i => by
    have hTi : T ^ (i : ℕ) ≤ T ^ d := pow_le_pow_right₀ hT1 i.2.le
    have e : lexObj (2 ^ h) c i = T ^ d * c i + T ^ (i : ℕ) := rfl
    rw [e]
    calc |T ^ d * c i + T ^ (i : ℕ)| ≤ |T ^ d * c i| + |T ^ (i : ℕ)| := abs_add_le _ _
      _ = T ^ d * |c i| + T ^ (i : ℕ) := by
          rw [abs_mul, abs_of_pos (pow_pos hT0 d), abs_of_pos (pow_pos hT0 (i : ℕ))]
      _ ≤ T ^ d * 2 ^ s + T ^ d := by gcongr; exact hc i
      _ ≤ 2 ^ ((2 * h + 2) * d) * 2 ^ s + 2 ^ ((2 * h + 2) * d) := by gcongr
      _ ≤ 2 ^ ((2 * h + 2) * d + s + 1) := by
          rw [pow_succ, pow_add]
          nlinarith [one_le_pow₀ (M₀ := ℤ) (a := 2) (n := s) (by norm_num),
            pow_pos (two_pos : (0 : ℤ) < 2) ((2 * h + 2) * d)]
  have hsum : ∑ i, |lexObj (2 ^ h) c i| ≤ 2 ^ lexBits d h s := by
    calc ∑ i, |lexObj (2 ^ h) c i| ≤ ∑ _i : Fin d, (2 : ℤ) ^ ((2 * h + 2) * d + s + 1) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = d * 2 ^ ((2 * h + 2) * d + s + 1) := by simp
      _ ≤ 2 ^ d * 2 ^ ((2 * h + 2) * d + s + 1) := by
          gcongr; exact_mod_cast (Nat.lt_two_pow_self).le
      _ = 2 ^ lexBits d h s := by rw [← pow_add, lexBits]; congr 1; ring
  have : ((∑ i, |lexObj (2 ^ h) c i| : ℤ) : ℝ) ≤ ((2 ^ lexBits d h s : ℤ) : ℝ) := by
    exact_mod_cast hsum
  push_cast at this
  exact this

end Ellipsoid
