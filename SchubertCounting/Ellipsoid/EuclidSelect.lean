module

public import SchubertCounting.Ellipsoid.EuclidConv
public import SchubertCounting.LinearProgramming.Vectors.Loop

/-!
# Selecting the closest convergent with bounded denominator

Run the Euclidean algorithm on `(X, Y)` for `N` steps; after step `i` the fraction `P/Q` of the
continuants is the `i`-th convergent of `x = X/Y` (`Ellipsoid.convergent_eq_euRun`). Keep the
first fraction with `Q ≤ H` that is strictly closer to `x` than every earlier kept one
(`Ellipsoid.selNext`); closeness is compared exactly as `|X Q − P Y| Q' < |X Q' − P' Y| Q`.

If `Y ≤ 2^p`, `N = 2p + 2` and `q` is a convergent of `x` with `q.den ≤ H` such that every
convergent with denominator at most `H` that is at least as close to `x` equals `q`, then the
kept fraction is `q` (`Ellipsoid.selRun_eq`). This is the rounding step of the ellipsoid method
(Grötschel, Lovász and Schrijver, *Geometric Algorithms and Combinatorial Optimization*, §5.1,
with the continued fraction method in place of simultaneous approximation).

## Main definitions

* `Ellipsoid.SelState`, `Ellipsoid.selNext`, `Ellipsoid.selRun`.

## Main results

* `Ellipsoid.selRun_eq`.
-/

@[expose] public section

namespace Ellipsoid

open LinearProgramming

/-- The Euclidean state with the kept fraction `bp/bq`. -/
structure SelState where
  /-- The state of the Euclidean algorithm. -/
  eu : EuState
  /-- The numerator of the kept fraction. -/
  bp : ℤ
  /-- The denominator of the kept fraction. -/
  bq : ℤ

/-- Step `i` of the selection: one Euclidean step, and the new fraction is kept if its
denominator is at most `H` and it is the first one or strictly closer to `X/Y`. -/
def selNext (X Y H : ℤ) (i : ℕ) (s : SelState) : SelState :=
  if (euNext s.eu).q ≤ H ∧ (i = 0 ∨ |X * (euNext s.eu).q - (euNext s.eu).p * Y| * s.bq <
      |X * s.bq - s.bp * Y| * (euNext s.eu).q) then
    ⟨euNext s.eu, (euNext s.eu).p, (euNext s.eu).q⟩
  else ⟨euNext s.eu, s.bp, s.bq⟩

/-- The selection after `N` steps. -/
def selRun (X Y H : ℤ) (N : ℕ) : SelState := loopN (selNext X Y H) N ⟨⟨X, Y, 1, 0, 0, 1⟩, 0, 0⟩

/-- The Euclidean part of the selection is the Euclidean run. -/
theorem selRun_eu (X Y H : ℤ) (N : ℕ) : (selRun X Y H N).eu = euRun X Y N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [selRun, loopN_succ, ← selRun, euRun_succ, ← ih, selNext]
    split_ifs <;> rfl

/-- **The kept fraction.** After `N ≥ 1` steps (with `H ≥ 1`) the kept fraction is one of the
fractions `Pₖ₊₁/Qₖ₊₁`, `k < N`, with `Qₖ₊₁ ≤ H`, and no such fraction is strictly closer. -/
theorem selRun_spec (X Y H : ℤ) (hY : 0 < Y) (hH : 1 ≤ H) (N : ℕ) (hN : 1 ≤ N) :
    (∃ k < N, (selRun X Y H N).bp = (euRun X Y (k + 1)).p ∧
      (selRun X Y H N).bq = (euRun X Y (k + 1)).q ∧ (euRun X Y (k + 1)).q ≤ H) ∧
    ∀ k < N, (euRun X Y (k + 1)).q ≤ H →
      |X * (selRun X Y H N).bq - (selRun X Y H N).bp * Y| * (euRun X Y (k + 1)).q ≤
        |X * (euRun X Y (k + 1)).q - (euRun X Y (k + 1)).p * Y| * (selRun X Y H N).bq := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hstep : selRun X Y H (N + 1) = selNext X Y H N (selRun X Y H N) := loopN_succ _ _ _
    have heu : euNext (selRun X Y H N).eu = euRun X Y (N + 1) := by
      rw [selRun_eu, euRun_succ]
    rw [hstep, selNext, heu]
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · have hq1 : (euRun X Y 1).q = 1 := by
        simp [euRun, euNext, hY]
      simp only [hq1, hH, true_and, true_or, ↓reduceIte]
      refine ⟨⟨0, by omega, rfl, by simp [hq1], by simp [hq1, hH]⟩, fun k hk _ => ?_⟩
      obtain rfl : k = 0 := by omega
      rw [hq1]
    obtain ⟨⟨j, hj, hbp, hbq, hjH⟩, hbest⟩ := ih (by omega)
    have hqpos : ∀ k, 0 < (euRun X Y (k + 1)).q := fun k => (den_euRun X Y hY k).1
    split_ifs with hc
    · refine ⟨⟨N, by omega, rfl, rfl, hc.1⟩, fun k hk hkH => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have h1 := hbest k hk hkH
        rcases hc.2 with h0 | h2
        · omega
        rw [hbq, hbp] at h1 h2
        have hb := hqpos j
        have hk' := hqpos k
        have hN' := hqpos N
        nlinarith [abs_nonneg (X * (euRun X Y (N + 1)).q - (euRun X Y (N + 1)).p * Y),
          abs_nonneg (X * (euRun X Y (j + 1)).q - (euRun X Y (j + 1)).p * Y),
          abs_nonneg (X * (euRun X Y (k + 1)).q - (euRun X Y (k + 1)).p * Y)]
      · exact le_rfl
    · refine ⟨⟨j, by omega, hbp, hbq, hjH⟩, fun k hk hkH => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hbest k hk hkH
      · push Not at hc
        exact (hc hkH).2

/-- The distance of `P/Q` to `X/Y` as an integer quotient. -/
theorem abs_sub_frac (X Y P Q : ℤ) (hY : 0 < Y) (hQ : 0 < Q) :
    |(X : ℝ) / Y - (((P : ℚ) / Q : ℚ) : ℝ)| = ((|X * Q - P * Y| : ℤ) : ℝ) / (Y * Q) := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  push_cast
  rw [div_sub_div _ _ hY'.ne' hQ'.ne', abs_div, abs_of_pos (mul_pos hY' hQ'),
    show (X : ℝ) * Q - Y * P = X * Q - P * Y by ring]

/-- All convergents of `X/Y` occur among the first `2p + 2` fractions of the Euclidean
algorithm when `Y ≤ 2^p`. -/
theorem convergent_eq_euRun_lt (X Y : ℤ) (hY : 0 < Y) {p : ℕ} (hYp : Y ≤ 2 ^ p) (n : ℕ) :
    ∃ k < 2 * p + 2, ((X : ℝ) / Y).convergent n =
      ((euRun X Y (k + 1)).p : ℚ) / (euRun X Y (k + 1)).q := by
  rcases lt_or_ge n (2 * p + 2) with h | h
  · exact ⟨n, h, convergent_eq_euRun X Y hY n⟩
  · refine ⟨2 * p + 1, by omega, ?_⟩
    rw [convergent_eq_euRun X Y hY n]
    have hz := euRun_b_eq_zero X Y hY.le hYp
    rw [show n + 1 = (2 * p + 2) + (n - 1 - 2 * p) by omega, euRun_of_b_eq_zero X Y hz]

/-- **The selected fraction is the wanted convergent.** If `0 < Y ≤ 2^p`, `H ≥ 1`, and `q` is a
convergent of `X/Y` with `q.den ≤ H` such that every convergent with denominator at most `H`
that is at least as close to `X/Y` equals `q`, then after `2p + 2` steps the kept fraction
is `q`. -/
theorem selRun_eq (X Y : ℤ) (hY : 0 < Y) {H : ℕ} (hH : 1 ≤ H) {p : ℕ} (hYp : Y ≤ 2 ^ p)
    {q : ℚ} (hq : q.den ≤ H) (hconv : ∃ n, ((X : ℝ) / Y).convergent n = q)
    (huniq : ∀ n, (((X : ℝ) / Y).convergent n).den ≤ H →
      |(X : ℝ) / Y - ((X : ℝ) / Y).convergent n| ≤ |(X : ℝ) / Y - q| →
        ((X : ℝ) / Y).convergent n = q) :
    ((selRun X Y H (2 * p + 2)).bp : ℚ) / (selRun X Y H (2 * p + 2)).bq = q := by
  have hH' : (1 : ℤ) ≤ H := by exact_mod_cast hH
  obtain ⟨⟨k₀, hk₀, hbp, hbq, hk₀H⟩, hbest⟩ := selRun_spec X Y H hY hH' (2 * p + 2) (by omega)
  obtain ⟨n, hn⟩ := hconv
  obtain ⟨k, hk, hkq⟩ := convergent_eq_euRun_lt X Y hY hYp n
  rw [hn] at hkq
  obtain ⟨hQk, hdenk⟩ := den_euRun X Y hY k
  obtain ⟨hQ₀, hden₀⟩ := den_euRun X Y hY k₀
  have hkH : (euRun X Y (k + 1)).q ≤ H := by
    rw [← hdenk, ← hkq]; exact_mod_cast hq
  have hcmp := hbest k hk hkH
  rw [hbp, hbq] at hcmp ⊢
  rw [← convergent_eq_euRun X Y hY k₀]
  apply huniq k₀
  · rw [convergent_eq_euRun X Y hY k₀]
    have : ((((euRun X Y (k₀ + 1)).p : ℚ) / (euRun X Y (k₀ + 1)).q).den : ℤ) ≤ H := by
      rw [hden₀]; exact hk₀H
    exact_mod_cast this
  · rw [convergent_eq_euRun X Y hY k₀, hkq, abs_sub_frac _ _ _ _ hY hQ₀,
      abs_sub_frac _ _ _ _ hY hQk]
    have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
    have h0 : (0 : ℝ) < (euRun X Y (k₀ + 1)).q := by exact_mod_cast hQ₀
    have h1 : (0 : ℝ) < (euRun X Y (k + 1)).q := by exact_mod_cast hQk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : ((|X * (euRun X Y (k₀ + 1)).q - (euRun X Y (k₀ + 1)).p * Y| *
        (euRun X Y (k + 1)).q : ℤ) : ℝ) ≤ ((|X * (euRun X Y (k + 1)).q -
        (euRun X Y (k + 1)).p * Y| * (euRun X Y (k₀ + 1)).q : ℤ) : ℝ) := by exact_mod_cast hcmp
    push_cast at hc ⊢
    nlinarith [mul_le_mul_of_nonneg_left hc hY'.le]

end Ellipsoid
