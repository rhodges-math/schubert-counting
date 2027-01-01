module

public import SchubertCounting.Ellipsoid.Vertices
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Int.Basic

/-!
# Recovering a small rational point from a close approximation

Two distinct rationals with denominators at most `H` differ by at least `1/H²`. Hence a rational
`q` with denominator at most `H` and `|x − q| < 1/(2H²)` is the closest such rational to `x`
(`Ellipsoid.eq_of_near`), and by Legendre's theorem it is a continued-fraction convergent of `x`
(`Real.exists_rat_eq_convergent`). So `q` is found as the convergent of `x` with denominator at
most `H` that is closest to `x` (`Ellipsoid.recover_coord`).

For a small point `v` (`Ellipsoid.IsSmall`) and a point `x` with `‖x − v‖ < 1/(2H²)` in the
maximum norm, every coordinate of `v` is recovered this way from the coordinate of `x`
(`Ellipsoid.recover`). This is the exact rounding step of the ellipsoid method; it replaces the
simultaneous Diophantine approximation of Grötschel, Lovász and Schrijver, which is needed only
for lower-dimensional polyhedra.

## Main results

* `Ellipsoid.eq_of_near`, `Ellipsoid.recover_coord`, `Ellipsoid.recover`.
-/

@[expose] public section

namespace Ellipsoid

variable {d : ℕ}

/-- A nonzero rational is at least `1/den` in absolute value. -/
theorem one_div_den_le_abs {s : ℚ} (hs : s ≠ 0) : 1 / (s.den : ℝ) ≤ |(s : ℝ)| := by
  have hden : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hnum : (1 : ℝ) ≤ |(s.num : ℝ)| := by
    have : (1 : ℤ) ≤ |s.num| := Int.one_le_abs (Rat.num_ne_zero.mpr hs)
    exact_mod_cast this
  rw [Rat.cast_def, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hnum hden.le

/-- **Uniqueness of close small rationals.** If `q.den ≤ H`, `|x − q| < 1/(2H²)`, and `r` is a
rational with `r.den ≤ H` at least as close to `x`, then `r = q`. -/
theorem eq_of_near {H : ℕ} {q r : ℚ} (hq : q.den ≤ H) (hr : r.den ≤ H) {x : ℝ}
    (hxq : |x - q| < 1 / (2 * (H : ℝ) ^ 2)) (hxr : |x - r| ≤ |x - q|) : r = q := by
  by_contra hne
  have hs : q - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hH : (0 : ℝ) < H := by
    have := q.pos; exact_mod_cast (show 0 < H by omega)
  have hden : ((q - r).den : ℝ) ≤ (H : ℝ) ^ 2 := by
    have h1 := Nat.le_of_dvd (Nat.mul_pos q.pos r.pos) (Rat.sub_den_dvd q r)
    have h2 : q.den * r.den ≤ H * H := Nat.mul_le_mul hq hr
    rw [sq]; exact_mod_cast h1.trans h2
  have h1 := one_div_den_le_abs hs
  have h2 : 1 / (H : ℝ) ^ 2 ≤ 1 / ((q - r).den : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (q - r).pos) hden
  have h3 : |((q - r : ℚ) : ℝ)| ≤ |x - q| + |x - r| := by
    rw [Rat.cast_sub]
    calc |(q : ℝ) - r| = |(x - r) - (x - q)| := by ring_nf
      _ ≤ |x - r| + |x - q| := abs_sub _ _
      _ = _ := add_comm _ _
  have h4 : 1 / (H : ℝ) ^ 2 = 2 * (1 / (2 * (H : ℝ) ^ 2)) := by field_simp
  linarith

/-- **Recovering one coordinate.** If `q.den ≤ H` and `|x − q| < 1/(2H²)`, then `q` is a
convergent of `x`, and every convergent of `x` with denominator at most `H` that is at least as
close to `x` equals `q`. -/
theorem recover_coord {H : ℕ} {q : ℚ} (hq : q.den ≤ H) {x : ℝ}
    (hxq : |x - q| < 1 / (2 * (H : ℝ) ^ 2)) :
    (∃ n, x.convergent n = q) ∧
      ∀ n, (x.convergent n).den ≤ H → |x - x.convergent n| ≤ |x - q| → x.convergent n = q := by
  refine ⟨?_, fun n hn hclose => eq_of_near hq hn hxq hclose⟩
  have hH : (q.den : ℝ) ≤ H := by exact_mod_cast hq
  have hlt : |x - q| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    refine lt_of_lt_of_le hxq (one_div_le_one_div_of_le (by positivity) ?_)
    have : (0 : ℝ) ≤ q.den := Nat.cast_nonneg _
    nlinarith
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent hlt
  exact ⟨n, hn.symm⟩

/-- The coordinates of a small point are rationals with denominator at most `H`. -/
theorem isSmall_coord {H : ℕ} {v : Fin d → ℝ} (hv : IsSmall H v) :
    ∃ q : Fin d → ℚ, (∀ j, (q j).den ≤ H) ∧ ∀ j, v j = q j := by
  obtain ⟨D, hD, hDH, N, -, hN⟩ := hv
  refine ⟨fun j => (N j : ℚ) / D, fun j => ?_, fun j => by rw [hN j]; push_cast; rfl⟩
  have h1 : (((N j : ℚ) / D).den : ℤ) ∣ D := by
    rw [← Rat.divInt_eq_div]; exact Rat.den_dvd _ _
  have := Int.le_of_dvd hD h1
  show (((N j : ℚ) / D).den) ≤ H
  omega

/-- **Recovering a small point.** If `v` is small with bound `H` and `‖x − v‖ < 1/(2H²)` in the
maximum norm, then each coordinate `vⱼ` is a convergent of `xⱼ`, and it is the only convergent
with denominator at most `H` that is at least as close to `xⱼ`. -/
theorem recover {H : ℕ} {v x : Fin d → ℝ} (hv : IsSmall H v)
    (hx : ‖x - v‖ < 1 / (2 * (H : ℝ) ^ 2)) :
    ∃ q : Fin d → ℚ, (∀ j, v j = q j) ∧ ∀ j, (∃ n, (x j).convergent n = q j) ∧
      ∀ n, ((x j).convergent n).den ≤ H → |x j - (x j).convergent n| ≤ |x j - q j| →
        (x j).convergent n = q j := by
  obtain ⟨q, hqH, hvq⟩ := isSmall_coord hv
  refine ⟨q, hvq, fun j => recover_coord (hqH j) ?_⟩
  rw [← hvq j]
  calc |x j - v j| = ‖(x - v) j‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖x - v‖ := norm_le_pi_norm _ j
    _ < _ := hx

end Ellipsoid
