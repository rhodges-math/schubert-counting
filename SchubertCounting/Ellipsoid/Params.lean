module

public import SchubertCounting.Ellipsoid.Run

/-!
# Parameters of the rounded ellipsoid method

For dimension `d ≥ 2` let `x = 1/(8 d (d + 1))` and choose

* the blow-up `μ = 1 + x` (`Ellipsoid.parMu`),
* the centre error `δ = x/8` (`Ellipsoid.parDelta`),
* the entry error `ε = λ*/(16 d² (d + 1))`, where `λ* = (d/(d + 1))^{2(K+1)} λ₀` is the smallest
  lower bound of the forms along a run of `K` steps (`Ellipsoid.parEps`).

Then the rounding condition `(1 + δ)² ≤ μ − d ε/λ*` of `Ellipsoid.RunStep` holds
(`Ellipsoid.par_round`), and the determinant factor per step is at most `exp(−1/(2(d + 1)))`
(`Ellipsoid.runFactor_par_le`): the blow-up and the entry error each cost at most
`exp(1/(8(d + 1)))`, against the gain `exp(−1/(d + 1))` of the exact cut. After
`K = 2(d + 1) B` steps the determinant has shrunk by `2^{−B}` (`Ellipsoid.runFactor_pow_le`).

## Main definitions

* `Ellipsoid.parMu`, `Ellipsoid.parDelta`, `Ellipsoid.parEps`.

## Main results

* `Ellipsoid.par_round`, `Ellipsoid.runFactor_par_le`, `Ellipsoid.runFactor_pow_le`.
-/

@[expose] public section

namespace Ellipsoid

variable {d : ℕ}

/-- The basic small quantity `1/(8 d (d + 1))`. -/
noncomputable def parX (d : ℕ) : ℝ := 1 / (8 * d * (d + 1))

/-- The blow-up factor `1 + 1/(8 d (d + 1))`. -/
noncomputable def parMu (d : ℕ) : ℝ := 1 + parX d

/-- The centre error `1/(64 d (d + 1))`. -/
noncomputable def parDelta (d : ℕ) : ℝ := parX d / 8

/-- The entry error `λ*/(16 d² (d + 1))` for a run of `K` steps from the lower bound `λ₀`. -/
noncomputable def parEps (d K : ℕ) (lam₀ : ℝ) : ℝ :=
  lamRatio d * (lamRatio d ^ K * lam₀) / (16 * (d : ℝ) ^ 2 * (d + 1))

/-- The parameter `x` is positive. -/
theorem parX_pos (hd : 2 ≤ d) : 0 < parX d := by
  have := two_le_cast hd; unfold parX; positivity

/-- The parameter `x` is at most `1/48`. -/
theorem parX_le (hd : 2 ≤ d) : parX d ≤ 1 / 48 := by
  have := two_le_cast hd
  unfold parX
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

/-- The rounding condition holds for the chosen parameters. -/
theorem par_round (hd : 2 ≤ d) (K : ℕ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    (1 + parDelta d) ^ 2 ≤
      parMu d - d * parEps d K lam₀ / (lamRatio d * (lamRatio d ^ K * lam₀)) := by
  have hD := two_le_cast hd
  have hr := lamRatio_pos hd
  have hls : 0 < lamRatio d * (lamRatio d ^ K * lam₀) := by positivity
  have hx := parX_pos hd
  have hx1 := parX_le hd
  have he : (d : ℝ) * parEps d K lam₀ / (lamRatio d * (lamRatio d ^ K * lam₀)) = parX d / 2 := by
    unfold parEps parX
    field_simp
    ring
  rw [he]
  unfold parMu parDelta
  nlinarith

/-- `1 + y ≤ exp y`, raised to the `d`-th power. -/
theorem one_add_pow_le_exp {y : ℝ} (hy : 0 ≤ y) (d : ℕ) : (1 + y) ^ d ≤ Real.exp (d * y) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) d

/-- **The determinant factor per step** is at most `exp(−1/(2(d + 1)))` for the chosen
parameters. -/
theorem runFactor_par_le (hd : 2 ≤ d) (K : ℕ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    runFactor d K (parMu d) (parEps d K lam₀) lam₀ ≤ Real.exp (-(1 / (2 * ((d : ℝ) + 1)))) := by
  have hD := two_le_cast hd
  have hr := lamRatio_pos hd
  have hls : 0 < lamRatio d * (lamRatio d ^ K * lam₀) := by positivity
  have hx := parX_pos hd
  have hμ1 : 1 ≤ parMu d := by unfold parMu; linarith
  set y := Real.sqrt d * parEps d K lam₀ / (parMu d * (lamRatio d * (lamRatio d ^ K * lam₀)))
  have hε0 : 0 ≤ parEps d K lam₀ := by unfold parEps; exact div_nonneg hls.le (by positivity)
  have hy0 : 0 ≤ y :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε0) (mul_pos (by linarith) hls).le
  have hsq : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left]
    · nlinarith
    · positivity
  have hy : y ≤ parX d := by
    have he : y = Real.sqrt d / (parMu d * (16 * (d : ℝ) ^ 2 * (d + 1))) := by
      simp only [y]; unfold parEps; field_simp
    rw [he]
    unfold parX
    rw [div_le_div_iff₀ (by unfold parMu; positivity) (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 8 * d * (d + 1))
    have h6 : 16 * (d : ℝ) ^ 2 * (d + 1) ≤ parMu d * (16 * (d : ℝ) ^ 2 * (d + 1)) :=
      le_mul_of_one_le_left (by positivity) hμ1
    nlinarith
  have h1 : parMu d ^ d ≤ Real.exp (d * parX d) := one_add_pow_le_exp hx.le d
  have h2 : (1 + y) ^ d ≤ Real.exp (d * parX d) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) d).trans (one_add_pow_le_exp hx.le d)
  have h3 := cutFactor_le_exp hd
  have hdx : (d : ℝ) * parX d = 1 / (8 * ((d : ℝ) + 1)) := by unfold parX; field_simp
  have hq : 0 ≤ dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
    have := (dil_pos hd).le
    have : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
    positivity
  unfold runFactor
  calc parMu d ^ d * (1 + y) ^ d * (dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)))
      ≤ Real.exp (d * parX d) * Real.exp (d * parX d) * Real.exp (-(1 / ((d : ℝ) + 1))) := by
        gcongr
    _ = Real.exp (2 * (d * parX d) - 1 / ((d : ℝ) + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(1 / (2 * ((d : ℝ) + 1)))) := by
        apply Real.exp_le_exp.mpr
        rw [hdx]
        have : (0 : ℝ) < d + 1 := by linarith
        have he : 2 * (1 / (8 * ((d : ℝ) + 1))) - 1 / ((d : ℝ) + 1) =
            -(3 / (4 * ((d : ℝ) + 1))) := by
          field_simp; ring
        rw [he, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- After `K = 2(d + 1) B` steps the product of the factors is at most `2^{−B}`. -/
theorem runFactor_pow_le (hd : 2 ≤ d) (B : ℕ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    runFactor d (2 * (d + 1) * B) (parMu d) (parEps d (2 * (d + 1) * B) lam₀) lam₀ ^
      (2 * (d + 1) * B) ≤ (1 / 2) ^ B := by
  have hD := two_le_cast hd
  have h0 : 0 ≤ runFactor d (2 * (d + 1) * B) (parMu d) (parEps d (2 * (d + 1) * B) lam₀) lam₀ := by
    unfold runFactor parEps
    have hr := lamRatio_pos hd
    have := (dil_pos hd).le
    have : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
    have : (1 : ℝ) ≤ parMu d := by unfold parMu; linarith [parX_pos hd]
    positivity
  refine (pow_le_pow_left₀ h0 (runFactor_par_le hd _ hlam₀) _).trans ?_
  rw [← Real.exp_natCast_mul]
  have he : ((2 * (d + 1) * B : ℕ) : ℝ) * -(1 / (2 * ((d : ℝ) + 1))) = (B : ℝ) * (-1) := by
    push_cast; field_simp
  rw [he, Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (Real.exp_nonneg _) ?_ B
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h2

end Ellipsoid
