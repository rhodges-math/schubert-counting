module

public import SchubertCounting.Ellipsoid.WordStep

/-!
# Agreement of the word step with the dyadic step

For states with entries at most `2^E`, cut directions and objectives at most `2^L`,
`d + 1 ≤ 2^q`, `L ≤ q`, width `W ≥ 2E + 9q + 6` and `B = E + 2q + 1` square-root bits, every
quantity the step divides, compares or takes the root of fits its word, so the word step is
the dyadic step (`Ellipsoid.wNext_eq`).

## Main results

* `Ellipsoid.abs_muNum_le`, `Ellipsoid.abs_muDen_le`, `Ellipsoid.wNext_eq`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix LinearProgramming

variable {d : ℕ}

/-- The size of `muNum d`. -/
theorem abs_muNum_le {q : ℕ} (hdq : (d : ℤ) + 1 ≤ 2 ^ q) : |muNum d| ≤ 2 ^ (4 * q + 3) := by
  have hD : (0 : ℤ) ≤ d := by positivity
  have h0 : 0 ≤ muNum d := by unfold muNum; positivity
  rw [abs_of_nonneg h0]
  have h1 : (8 * (d : ℤ) * (d + 1) + 1) ≤ 8 * (2 ^ q) ^ 2 := by
    have : ((d : ℤ) + 1) ^ 2 ≤ (2 ^ q) ^ 2 := pow_le_pow_left₀ (by positivity) hdq 2
    nlinarith
  have h2 : (d : ℤ) ^ 2 ≤ (2 ^ q) ^ 2 := pow_le_pow_left₀ hD (by linarith) 2
  calc muNum d = (8 * (d : ℤ) * (d + 1) + 1) * d ^ 2 := rfl
    _ ≤ 8 * (2 ^ q) ^ 2 * (2 ^ q) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 ^ (4 * q + 3) := by ring

/-- The size of `muDen d`. -/
theorem abs_muDen_le (hd : 2 ≤ d) {q : ℕ} (hdq : (d : ℤ) + 1 ≤ 2 ^ q) :
    |muDen d| ≤ 2 ^ (5 * q + 3) := by
  have hD : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ muDen d := (muDen_pos hd).le
  rw [abs_of_nonneg h0]
  have h1 : (d : ℤ) ≤ 2 ^ q := by linarith
  have h2 : (d : ℤ) ^ 2 - 1 ≤ (2 ^ q) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) h1 2; linarith
  have h3 : (0 : ℤ) ≤ (d : ℤ) ^ 2 - 1 := by nlinarith
  calc muDen d = 8 * (d : ℤ) * (d + 1) * ((d : ℤ) ^ 2 - 1) * (d + 1) := rfl
    _ ≤ 8 * 2 ^ q * 2 ^ q * (2 ^ q) ^ 2 * 2 ^ q := by gcongr
    _ = 2 ^ (5 * q + 3) := by ring

/-- **The word step is the dyadic step** for states and directions of bounded size. -/
theorem wNext_eq (hd : 2 ≤ d) {W B E L q : ℕ} (hq1 : 1 ≤ q) (hdq : (d : ℤ) + 1 ≤ 2 ^ q)
    (hLq : L ≤ q) (hW : 2 * E + 9 * q + 6 ≤ W) (hB : B = E + 2 * q + 1) {c : Fin d → ℤ}
    {orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)} {s : DyState d}
    (hM : ∀ i j, |s.mat i j| ≤ 2 ^ E) (hx : ∀ i, |s.ctr i| ≤ 2 ^ E)
    (hb : ∀ i, |s.best i| ≤ 2 ^ E) (hc : ∀ j, |c j| ≤ 2 ^ L)
    (hg : ∀ j, |dyDir c orc s.ctr j| ≤ 2 ^ L)
    (hS : 0 < dyDir c orc s.ctr ⬝ᵥ s.mat *ᵥ dyDir c orc s.ctr) :
    wNext W B c orc s = dyNext c orc s := by
  have hd' : (d : ℤ) ≤ 2 ^ q := by linarith
  have hd1 : |(d : ℤ) + 1| ≤ 2 ^ q := by rw [abs_of_nonneg (by positivity)]; exact hdq
  have htwo : |(2 : ℤ)| ≤ 2 ^ 1 := by norm_num
  have hMg : ∀ i, |(s.mat *ᵥ dyDir c orc s.ctr) i| ≤ 2 ^ (E + 2 * q) := fun i =>
    pw_mono (pw_sum (fun j => pw_mul (hM i j) (hg j)) hd') (by omega)
  have hSb : |dyDir c orc s.ctr ⬝ᵥ s.mat *ᵥ dyDir c orc s.ctr| ≤ 2 ^ (E + 4 * q) :=
    pw_mono (pw_sum (fun i => pw_mul (hg i) (hMg i)) hd') (by omega)
  have hmat : wMat W s.mat (dyDir c orc s.ctr) = dyMat s.mat (dyDir c orc s.ctr) := by
    refine wMat_eq hd hS (fun i j => fits_of_pw ?_ (m := 2 * E + 9 * q + 4) (by omega))
      (fits_of_pw (pw_mul (abs_muDen_le hd hdq) hSb) (by omega))
    have hdiff := pw_sub (m := 2 * E + 5 * q)
      (pw_mono (pw_mul (pw_mul hd1 hSb) (hM i j)) (by omega))
      (pw_mono (pw_mul (pw_mul htwo (hMg i)) (hMg j)) (by omega))
    exact pw_mono (pw_mul (abs_muNum_le hdq) hdiff) (by omega)
  have hden : |((d : ℤ) + 1) ^ 2 * (dyDir c orc s.ctr ⬝ᵥ s.mat *ᵥ dyDir c orc s.ctr)| ≤
      2 ^ (E + 6 * q) := by
    rw [sq]; exact pw_mono (pw_mul (pw_mul hd1 hd1) hSb) (by omega)
  have hctr : wCtr W B s.mat s.ctr (dyDir c orc s.ctr) = dyCtr s.mat s.ctr (dyDir c orc s.ctr) :=
    funext fun i => by
      simp only [wCtr, dyCtr]
      rw [wShift_eq hS (n := E + 2 * q) (hMg i) (by omega) (by omega)
        (fits_of_pw (hMg i) (by omega))
        (fits_of_pw (pw_mul (hMg i) (hMg i)) (by omega))
        (fits_of_pw hden (by omega))]
  have hcmp : negW W (c ⬝ᵥ s.best - c ⬝ᵥ s.ctr) ↔ c ⬝ᵥ s.best < c ⬝ᵥ s.ctr := by
    have h1 : |c ⬝ᵥ s.best| ≤ 2 ^ (E + 2 * q) :=
      pw_mono (pw_sum (fun j => pw_mul (hc j) (hb j)) hd') (by omega)
    have h2 : |c ⬝ᵥ s.ctr| ≤ 2 ^ (E + 2 * q) :=
      pw_mono (pw_sum (fun j => pw_mul (hc j) (hx j)) hd') (by omega)
    rw [negW_iff (fits_of_pw (pw_sub h1 h2) (by omega)), sub_neg]
  unfold wNext dyNext
  simp only [hmat, hctr, hcmp]
end Ellipsoid
