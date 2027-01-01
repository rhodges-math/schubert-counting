module

public import SchubertCounting.Ellipsoid.Euclid
public import Mathlib.Tactic.LinearCombination

/-!
# The Euclidean algorithm computes the convergents

For `Y > 0` the state of the Euclidean algorithm on `(X, Y)` after `k + 1` steps gives the `k`-th
convergent of `X/Y`: `(X/Y).convergent k = Pₖ₊₁/Qₖ₊₁` (`Ellipsoid.convergent_eq_euRun`), and
this fraction is in lowest terms with `Qₖ₊₁ ≥ 1` (`Ellipsoid.den_euRun`).

The proof follows the recursion of `Real.convergent`: while `bₖ > 0`,
`(X/Y).convergent (k + m) = Mₖ((aₖ/bₖ).convergent m)` for the Möbius map `Mₖ` of the continuant
matrix (`Ellipsoid.convergent_mob`), because `(a/b).convergent (m + 1) = ⌊a/b⌋ +
1/(b/(a mod b)).convergent m` and `M(q + 1/y) = (M [[q, 1], [1, 0]])(y)` for `y ≠ 0`. When the
remainder becomes zero, `aₖ/bₖ` is an integer and all later convergents are equal.

## Main results

* `Ellipsoid.convergent_eq_euRun`, `Ellipsoid.den_euRun`.
-/

@[expose] public section

namespace Ellipsoid

/-- The Möbius map of the identity. -/
theorem mob_init (y : ℚ) : mob ⟨0, 0, 1, 0, 0, 1⟩ y = y := by simp [mob]

/-- The Möbius map after one Euclidean step. -/
theorem mob_step (s : EuState) (n : ℤ) {y : ℚ} (hy : y ≠ 0) :
    mob s (n + y⁻¹) = mob ⟨0, 0, s.p * n + s.p', s.p, s.q * n + s.q', s.q⟩ y := by
  simp only [mob]
  rw [← mul_div_mul_right ((s.p : ℚ) * (n + y⁻¹) + s.p') ((s.q : ℚ) * (n + y⁻¹) + s.q') hy]
  push_cast
  congr 1 <;> field_simp <;> ring

/-- The divisor was positive before a positive divisor. -/
theorem euRun_b_pos_of_succ (X Y : ℤ) {k : ℕ} (h : 0 < (euRun X Y (k + 1)).b) :
    0 < (euRun X Y k).b := by
  by_contra h'
  rw [euRun_succ, euNext, ite_eq_right_of_eq_false _ _ (eq_false h')] at h
  exact h' h

/-- **The Möbius invariant.** While the remainder is positive, the convergents of `X/Y` are the
images of the convergents of `aₖ/bₖ` under the continuant matrix. -/
theorem convergent_mob (X Y : ℤ) (k : ℕ) (hk : 0 < (euRun X Y k).b) (m : ℕ) :
    ((X : ℝ) / Y).convergent (k + m) =
      mob (euRun X Y k) ((((euRun X Y k).a : ℝ) / (euRun X Y k).b).convergent m) := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.zero_add, euRun, Function.iterate_zero, id_eq]
    exact (mob_init _).symm
  | succ k ih =>
    have hk' := euRun_b_pos_of_succ X Y hk
    set s := euRun X Y k
    have hnext : euRun X Y (k + 1) =
        ⟨s.b, s.a % s.b, s.p * (s.a / s.b) + s.p', s.p, s.q * (s.a / s.b) + s.q', s.q⟩ := by
      rw [euRun_succ, euNext, ite_eq_left_of_eq_true _ _ (eq_true hk')]
    have hb' : 0 < s.a % s.b := by rw [hnext] at hk; exact hk
    rw [show k + 1 + m = k + (m + 1) by ring, ih hk' (m + 1), convergent_div_succ _ _ hk']
    have hy : 1 ≤ (((s.b : ℝ) / ((s.a % s.b : ℤ) : ℝ))).convergent m := by
      apply one_le_convergent
      have h1 : (0 : ℝ) < ((s.a % s.b : ℤ) : ℝ) := by exact_mod_cast hb'
      have h2 : ((s.a % s.b : ℤ) : ℝ) ≤ s.b := by
        exact_mod_cast (Int.emod_lt_of_pos _ hk').le
      rw [le_div_iff₀ h1]; linarith
    rw [mob_step s _ (by positivity), hnext]
    rfl

/-- **Convergents from the Euclidean algorithm.** For `Y > 0`, the `k`-th convergent of `X/Y` is
`Pₖ₊₁/Qₖ₊₁`. -/
theorem convergent_eq_euRun (X Y : ℤ) (hY : 0 < Y) (k : ℕ) :
    ((X : ℝ) / Y).convergent k = ((euRun X Y (k + 1)).p : ℚ) / (euRun X Y (k + 1)).q := by
  classical
  have hnn := euRun_b_nonneg X Y hY.le
  -- the value at an index where the remainder is still positive
  have hpos : ∀ j, 0 < (euRun X Y j).b → ∀ m, (euRun X Y j).a % (euRun X Y j).b = 0 ∨ m = 0 →
      ((X : ℝ) / Y).convergent (j + m) =
        ((euRun X Y (j + 1)).p : ℚ) / (euRun X Y (j + 1)).q := by
    intro j hj m hm
    set s := euRun X Y j
    have hnext : euRun X Y (j + 1) =
        ⟨s.b, s.a % s.b, s.p * (s.a / s.b) + s.p', s.p, s.q * (s.a / s.b) + s.q', s.q⟩ := by
      rw [euRun_succ, euNext, ite_eq_left_of_eq_true _ _ (eq_true hj)]
    rw [convergent_mob X Y j hj m, hnext]
    have hc : ((s.a : ℝ) / s.b).convergent m = ((s.a / s.b : ℤ) : ℚ) := by
      rcases hm with hm | rfl
      · have hdvd : s.b ∣ s.a := Int.dvd_of_emod_eq_zero hm
        have : (s.a : ℝ) / s.b = ((s.a / s.b : ℤ) : ℝ) := by
          rw [Int.cast_div hdvd (by exact_mod_cast hj.ne')]
        rw [this, Real.convergent_of_int]
      · rw [Real.convergent_zero, floor_div_eq _ _ hj]
    rw [hc, mob]
    push_cast
    rfl
  by_cases hk : 0 < (euRun X Y k).b
  · simpa using hpos k hk 0 (Or.inr rfl)
  have hex : ∃ j, (euRun X Y j).b = 0 := ⟨k, by have := hnn k; omega⟩
  set t := Nat.find hex
  have ht : (euRun X Y t).b = 0 := Nat.find_spec hex
  have htk : t ≤ k := Nat.find_min' hex (by have := hnn k; omega)
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at ht; simp [euRun] at ht; omega
  obtain ⟨j, hj1⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  rw [hj1] at ht htk
  have hj : 0 < (euRun X Y j).b := by
    have := Nat.find_min hex (show j < t by omega)
    have := hnn j; omega
  have hmod : (euRun X Y j).a % (euRun X Y j).b = 0 := by
    rw [euRun_succ, euNext, ite_eq_left_of_eq_true _ _ (eq_true hj)] at ht
    exact ht
  have h1 := hpos j hj (k - j) (Or.inl hmod)
  rw [show j + (k - j) = k by omega] at h1
  rw [h1, show k + 1 = (j + 1) + (k - j) by omega, euRun_of_b_eq_zero X Y ht]

/-- The continuant determinant is `±1`. -/
theorem euRun_det (X Y : ℤ) (k : ℕ) :
    (euRun X Y k).p * (euRun X Y k).q' - (euRun X Y k).p' * (euRun X Y k).q = 1 ∨
      (euRun X Y k).p * (euRun X Y k).q' - (euRun X Y k).p' * (euRun X Y k).q = -1 := by
  induction k with
  | zero => left; simp [euRun]
  | succ k ih =>
    rw [euRun_succ, euNext]
    split_ifs
    · rcases ih with h | h
      · right; simp only; linear_combination -h
      · left; simp only; linear_combination -h
    · exact ih

/-- After the first step the lower continuants satisfy `Qₖ ≥ 1` and `Q'ₖ ≥ 0`. -/
theorem euRun_q_pos (X Y : ℤ) (hY : 0 < Y) (k : ℕ) :
    1 ≤ (euRun X Y (k + 1)).q ∧ 0 ≤ (euRun X Y (k + 1)).q' ∧
      (0 < (euRun X Y (k + 1)).b → (euRun X Y (k + 1)).b < (euRun X Y (k + 1)).a) := by
  induction k with
  | zero =>
    rw [euRun_succ]
    simp only [euRun, Function.iterate_zero, id_eq, euNext, hY, ↓reduceIte]
    refine ⟨by simp, by simp, fun h => Int.emod_lt_of_pos _ hY⟩
  | succ k ih =>
    obtain ⟨hq, hq', hab⟩ := ih
    rw [euRun_succ (k := k + 1), euNext]
    split_ifs with h
    · have hdiv : 1 ≤ (euRun X Y (k + 1)).a / (euRun X Y (k + 1)).b :=
        (Int.le_ediv_iff_mul_le h).mpr (by have := hab h; omega)
      refine ⟨by simp only; nlinarith, by simp only; omega, fun _ => ?_⟩
      exact Int.emod_lt_of_pos _ h
    · exact ⟨hq, hq', hab⟩

/-- **Lowest terms.** `Pₖ₊₁/Qₖ₊₁` has denominator exactly `Qₖ₊₁ ≥ 1`. -/
theorem den_euRun (X Y : ℤ) (hY : 0 < Y) (k : ℕ) :
    0 < (euRun X Y (k + 1)).q ∧
      ((((euRun X Y (k + 1)).p : ℚ) / (euRun X Y (k + 1)).q).den : ℤ) =
        (euRun X Y (k + 1)).q := by
  have hq := (euRun_q_pos X Y hY k).1
  set s := euRun X Y (k + 1)
  refine ⟨by omega, Rat.den_div_eq_of_coprime (by omega) ?_⟩
  have hco : IsCoprime s.p s.q := by
    rcases euRun_det X Y (k + 1) with h | h
    · exact ⟨s.q', -s.p', by linear_combination h⟩
    · exact ⟨-s.q', s.p', by linear_combination -h⟩
  rw [Int.isCoprime_iff_gcd_eq_one] at hco
  exact hco

end Ellipsoid
