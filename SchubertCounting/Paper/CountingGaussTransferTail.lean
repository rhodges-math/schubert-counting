module

public import SchubertCounting.Paper.CountingGaussTransferMin

/-!
# Finite Gauss minima at large costs

For a polynomial with integral coefficients the slopes are nonnegative. At
large cost, a term of slope zero beats every positive-slope term. A bounded
minimum therefore guarantees a term of slope zero. A change from a positive
initial slope forces a tie before the slope-zero term takes over.
-/

@[expose] public section

namespace Counting.GaussCostTerm

open Finset

variable {α : Type*} [Fintype α] [Nonempty α] (t : α → GaussCostTerm)

omit [Fintype α] [Nonempty α] in
private theorem threshold_spec (i : α) {B h : ℝ} (hs : 0 < (t i).slope)
    (hh : (B - (t i).intercept) / ((t i).slope : ℝ) ≤ h) : B ≤ (t i).eval h := by
  have hr : 0 < ((t i).slope : ℝ) := by exact_mod_cast hs
  have := (div_le_iff₀ hr).mp hh
  rw [eval, Rat.smul_def]
  linarith

/-- If all slopes are positive, the minimum eventually exceeds any fixed bound. -/
theorem eventually_bound_minValue (hs : ∀ i, 0 < (t i).slope) (B : ℝ) :
    ∃ H : ℝ, ∀ h ≥ H, B ≤ minValue t h := by
  let threshold (i : α) := (B - (t i).intercept) / ((t i).slope : ℝ)
  refine ⟨univ.sup' univ_nonempty threshold, fun h hh => (le_minValue_iff t).mpr ?_⟩
  intro i
  exact threshold_spec t i (hs i) ((le_sup' threshold (mem_univ i)).trans hh)

/-- A minimum bounded on the nonnegative costs has a term of slope zero. -/
theorem exists_zero_slope_of_bounded (hs : ∀ i, 0 ≤ (t i).slope) (B : ℝ)
    (hB : ∀ h : ℝ, 0 ≤ h → minValue t h ≤ B) : ∃ i, (t i).slope = 0 := by
  by_contra he
  have hp (i : α) : 0 < (t i).slope := lt_of_le_of_ne (hs i)
    (fun hi => he ⟨i, hi.symm⟩)
  obtain ⟨H, hH⟩ := eventually_bound_minValue t hp (B + 1)
  have h₁ := hH (max H 0) (le_max_left _ _)
  have h₂ := hB (max H 0) (le_max_right _ _)
  linarith

/-- A minimum eventually equals the least intercept among the slope-zero terms. -/
theorem minValue_eventually_eq_intercept {k : α} (hk : (t k).slope = 0)
    (hs : ∀ i, 0 ≤ (t i).slope)
    (hbest : ∀ i, (t i).slope = 0 → (t k).intercept ≤ (t i).intercept) :
    ∃ H : ℝ, ∀ h ≥ H, minValue t h = (t k).intercept := by
  classical
  let threshold (i : α) := ((t k).intercept - (t i).intercept) / ((t i).slope : ℝ)
  refine ⟨univ.sup' univ_nonempty threshold, fun h hh => le_antisymm ?_
    ((le_minValue_iff t).mpr ?_)⟩
  · simpa [eval, hk] using minValue_le t h k
  · intro i
    by_cases hzero : (t i).slope = 0
    · simpa [eval, hzero] using hbest i hzero
    · exact threshold_spec t i (lt_of_le_of_ne (hs i) (fun he => hzero he.symm))
        ((le_sup' threshold (mem_univ i)).trans hh)

/-- A positive-slope term which uniquely minimizes at cost zero must tie for the
minimum at some positive cost if there is a term of slope zero. -/
theorem exists_minValue_tie {k : α} (hk : 0 < (t k).slope)
    (hmin : ∀ i ≠ k, (t k).intercept < (t i).intercept)
    (hzero : ∃ i, (t i).slope = 0) :
    ∃ h : ℝ, 0 < h ∧ ∃ j ≠ k, minValue t h = (t k).eval h ∧
      minValue t h = (t j).eval h := by
  classical
  let smaller := univ.filter fun i => (t i).slope < (t k).slope
  let crossing (i : α) := ((t i).intercept - (t k).intercept) /
    ((t k).slope - (t i).slope : ℝ)
  have hn : smaller.Nonempty := by
    obtain ⟨i, hi⟩ := hzero
    exact ⟨i, by simpa [smaller, hi] using hk⟩
  obtain ⟨j, hj, hbest⟩ := smaller.exists_min_image crossing hn
  have hjs : (t j).slope < (t k).slope := (mem_filter.mp hj).2
  have hjk : j ≠ k := fun h => (h ▸ hjs).false
  have hd : 0 < ((t k).slope - (t j).slope : ℝ) := by exact_mod_cast sub_pos.mpr hjs
  have hpos : 0 < crossing j := div_pos (sub_pos.mpr (hmin j hjk)) hd
  have heq : (t k).eval (crossing j) = (t j).eval (crossing j) := by
    have h := (div_mul_cancel₀ ((t j).intercept - (t k).intercept) hd.ne')
    dsimp only [crossing] at h ⊢
    simp only [eval, Rat.smul_def]
    nlinarith
  have hkmin : minValue t (crossing j) = (t k).eval (crossing j) := by
    apply minValue_eq t
    intro i
    by_cases hi : (t i).slope < (t k).slope
    · have hdi : 0 < ((t k).slope - (t i).slope : ℝ) := by exact_mod_cast sub_pos.mpr hi
      have hl := (le_div_iff₀ hdi).mp (hbest i (mem_filter.mpr ⟨mem_univ i, hi⟩))
      simp only [eval, Rat.smul_def]
      nlinarith
    · by_cases hik : i = k
      · simp [hik]
      have hs : 0 ≤ ((t i).slope - (t k).slope : ℝ) := by
        exact_mod_cast sub_nonneg.mpr (le_of_not_gt hi)
      have hm := mul_nonneg hs hpos.le
      simp only [eval, Rat.smul_def]
      nlinarith [hmin i hik]
  exact ⟨crossing j, hpos, j, hjk, hkmin, hkmin.trans heq⟩

end Counting.GaussCostTerm
