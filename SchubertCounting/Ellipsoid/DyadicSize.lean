module

public import SchubertCounting.Ellipsoid.DyadicOpt
public import SchubertCounting.Ellipsoid.RunSize

/-!
# Sizes along the dyadic run

Along the dyadic run of `Ellipsoid.dyOptRun`, every entry of the matrix, the centre and the
kept centre is at most `2^{6p}` in absolute value, where `p = prec d h s`
(`Ellipsoid.dyOptRun_size`). This fixes the word width of the polynomial-time run.

## Main definitions

* `Ellipsoid.szExp d h s = 6 prec d h s`.

## Main results

* `Ellipsoid.h_le_prec`, `Ellipsoid.lexBits_le_prec`, `Ellipsoid.dyOptRun_size`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- The exponent `6p` of the size bound along the run. -/
def szExp (d h s : ℕ) : ℕ := 6 * prec d h s

/-- The objective exponent is at most `B`. -/
theorem lexBits_le_runB (hd : 1 ≤ d) (h s : ℕ) : lexBits d h s ≤ runB d h s := by
  unfold runB
  have : lexBits d h s ≤ 2 * d * (5 + 6 * h + lexBits d h s) := by nlinarith
  omega

/-- The vertex exponent is at most the objective exponent. -/
theorem h_le_lexBits (hd : 1 ≤ d) (h s : ℕ) : h ≤ lexBits d h s := by
  unfold lexBits; nlinarith

/-- `B ≤ K`. -/
theorem runB_le_runK (d h s : ℕ) : runB d h s ≤ runK d h s := by
  unfold runK; nlinarith

/-- The precision dominates the bit counts. -/
theorem lexBits_le_prec (hd : 1 ≤ d) (h s : ℕ) : lexBits d h s ≤ prec d h s := by
  have := lexBits_le_runB hd h s; have := runB_le_runK d h s; unfold prec; omega

/-- The vertex exponent is at most the precision. -/
theorem h_le_prec (hd : 1 ≤ d) (h s : ℕ) : h ≤ prec d h s :=
  (h_le_lexBits hd h s).trans (lexBits_le_prec hd h s)

/-- Powers of two are monotone. -/
theorem two_pow_le {a b : ℕ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  pow_le_pow_right₀ (by norm_num) hab

/-- The kept centre is `0` or an earlier centre. -/
theorem dyRun_best_le {c : Fin d → ℤ} {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} {s : DyState d}
    (hs : s.best = 0) {B : ℤ} (hB : 0 ≤ B) (k : ℕ)
    (hc : ∀ i < k, ∀ j, |(dyRun c orc s i).ctr j| ≤ B) : ∀ j, |(dyRun c orc s k).best j| ≤ B := by
  induction k with
  | zero => intro j; simp [dyRun, hs, hB]
  | succ k ih =>
    intro j
    rw [dyRun_succ]
    simp only [dyNext]
    split_ifs
    · exact hc k (by omega) j
    · exact ih (fun i hi => hc i (by omega)) j

/-- **Sizes along the dyadic run.** Every entry of the matrix, the centre and the kept centre
of the first `K + 1` states is at most `2^{6p}`. -/
theorem dyOptRun_size (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} (h s : ℕ) (c : Fin d → ℤ)
    {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} (horc : OrcSpec P (prec d h s) orc) :
    ∀ k ≤ runK d h s,
      (∀ i j, |(dyRun (lexObj (2 ^ h) c) orc (dyInit d (prec d h s) h) k).mat i j| ≤
        2 ^ szExp d h s) ∧
      (∀ i, |(dyRun (lexObj (2 ^ h) c) orc (dyInit d (prec d h s) h) k).ctr i| ≤
        2 ^ szExp d h s) ∧
      ∀ i, |(dyRun (lexObj (2 ^ h) c) orc (dyInit d (prec d h s) h) k).best i| ≤
        2 ^ szExp d h s := by
  set K := runK d h s with hKdef
  set p := prec d h s with hpdef
  set lam₀ : ℝ := (d : ℝ) * (2 ^ h) ^ 2
  set run := dyRun (lexObj (2 ^ h) c) orc (dyInit d p h) with hrundef
  have hD := two_le_cast hd
  have hlam₀ : 0 < lam₀ := by positivity
  have hμ : 1 ≤ parMu d := by unfold parMu; linarith [parX_pos hd]
  have hε0 : 0 ≤ parEps d K lam₀ := by
    have := lamRatio_pos hd; unfold parEps; positivity
  have hδ0 : 0 ≤ parDelta d := by unfold parDelta; linarith [parX_pos hd]
  have hδ1 : parDelta d ≤ 1 := by unfold parDelta; linarith [parX_le hd]
  have hround := par_round hd K hlam₀
  have hsteps := dyRun_runStep hd (lexObj_ne_zero (by omega) (Nat.one_le_two_pow (n := h)) c)
    horc hε0 hδ0 hround (budget_eps hd h s) (budget_delta hd h s)
  have hA₀ : dyA p (run 0).mat = lam₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := dyA_init p h
  have hA₀s : (dyA p (run 0).mat)ᵀ = dyA p (run 0).mat := by rw [hA₀]; simp
  have hform : ∀ u, form (dyA p (run 0).mat) u = lam₀ * (u ⬝ᵥ u) := fun u => by
    rw [hA₀, form, bil_smul_mat, bil_one]
  have ha₀ : dyV p (run 0).ctr = 0 := dyV_zero p
  have hsize := run_size hd hlam₀ hμ hε0 hδ0 hδ1 hround (par_fac hd K hlam₀)
    (fun i => dyA p (run i).mat) (fun i => dyV p (run i).ctr) hA₀s (fun u => (hform u).ge)
    (fun u => (hform u).le) ha₀ hsteps
  have hinv := run_inv hd hlam₀ hμ hε0 hδ0 hround (fun i => dyA p (run i).mat)
    (fun i => dyV p (run i).ctr) hA₀s (fun u => (hform u).ge) hsteps
  have hhp : h ≤ p := h_le_prec (by omega) h s
  have hKp : K + 3 * d + 7 = p := rfl
  have hdp : (d : ℝ) ≤ 2 ^ d := nat_le_two_pow d
  have h4p : (4 : ℝ) ^ p = 2 ^ (2 * p) := four_pow p
  have h2h : ((2 : ℝ) ^ h) ^ 2 = 2 ^ (2 * h) := by rw [← pow_mul, mul_comm]
  have hctr : ∀ k ≤ K, ∀ i, |(run k).ctr i| ≤ 2 ^ szExp d h s := by
    intro k hk i
    obtain ⟨-, ha⟩ := hsize k hk
    have h1 := ha i
    simp only [dyV, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    have hsq : Real.sqrt (2 ^ k * lam₀) ≤ 2 ^ k * d * 2 ^ h := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1k : (1 : ℝ) ≤ 2 ^ k * d := by
        have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := k); nlinarith
      have : (0 : ℝ) ≤ 2 ^ k * (d : ℝ) * (2 ^ h) ^ 2 := by positivity
      simp only [lam₀]; nlinarith
    have hk2 : 2 * (k : ℝ) ≤ 2 ^ (K + 1) := by
      have := nat_le_two_pow k
      have := two_pow_le (show k ≤ K from hk)
      rw [pow_succ]; linarith
    have hkK : (2 : ℝ) ^ k ≤ 2 ^ K := two_pow_le hk
    have hbound : (2 : ℝ) ^ (K + 1) * (2 ^ K * 2 ^ d * 2 ^ h) * 2 ^ p ≤ 2 ^ szExp d h s := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact two_pow_le (by unfold szExp; omega)
    have : |((run k).ctr i : ℝ)| ≤ 2 ^ szExp d h s := by
      refine h1.trans (le_trans ?_ hbound)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul hk2 (hsq.trans ?_) (Real.sqrt_nonneg _) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul hkK hdp (by positivity) (by positivity)
    exact_mod_cast this
  intro k hk
  refine ⟨fun i j => ?_, hctr k hk, ?_⟩
  · obtain ⟨hup, -⟩ := hsize k hk
    obtain ⟨hs, hl, -⟩ := hinv k hk
    have hpos : ∀ u, 0 ≤ form (dyA p (run k).mat) u := fun u =>
      (mul_nonneg (by have := lamRatio_pos hd; positivity) (dotProduct_self_nonneg' u)).trans
        (hl u)
    have hcs := bil_sq_le hs hpos (Pi.single i 1) (Pi.single j 1)
    have hb : bil (dyA p (run k).mat) (Pi.single i 1) (Pi.single j 1) = dyA p (run k).mat i j := by
      simp [bil]
    have hei : ∀ i', form (dyA p (run k).mat) (Pi.single i' 1) ≤ 2 ^ k * lam₀ := fun i' => by
      simpa [dotProduct_single] using hup (Pi.single i' 1)
    rw [hb] at hcs
    have hfi := hpos (Pi.single i 1)
    have hfj := hpos (Pi.single j 1)
    have h1 : |dyA p (run k).mat i j| ≤ 2 ^ k * lam₀ := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      calc dyA p (run k).mat i j ^ 2 ≤ _ := hcs
        _ ≤ (2 ^ k * lam₀) * (2 ^ k * lam₀) := mul_le_mul (hei i) (hei j) hfj (by positivity)
        _ = (2 ^ k * lam₀) ^ 2 := by ring
    simp only [dyA, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ p)] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    have hkK : (2 : ℝ) ^ k ≤ 2 ^ K := two_pow_le hk
    have hbound : (2 : ℝ) ^ K * (2 ^ d * 2 ^ (2 * h)) * 2 ^ (2 * p) ≤ 2 ^ szExp d h s := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact two_pow_le (by unfold szExp; omega)
    have : |((run k).mat i j : ℝ)| ≤ 2 ^ szExp d h s := by
      refine h1.trans (le_trans ?_ hbound)
      rw [h4p]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [lam₀]
      rw [h2h]
      exact mul_le_mul hkK (mul_le_mul_of_nonneg_right hdp (by positivity)) (by positivity)
        (by positivity)
    exact_mod_cast this
  · exact dyRun_best_le rfl (by positivity) k fun i hi j => hctr i (by omega) j

end Ellipsoid
