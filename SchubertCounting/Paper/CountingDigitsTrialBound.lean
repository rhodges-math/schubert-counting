module

public import SchubertCounting.Paper.CountingDigitsTrialPair

/-!
# Order bounds for the range in trial coordinates

For a division ring `D` (`IsOrdGe M e`: all entries of `M` have order at least `e`):

* `isOrdGe_inv`: the integral square `π^B M(Y)` has determinant order `≤ B₁`; all its diagonal
  orders in integral elimination are nonnegative and add to at most `B₁`, so its inverse has
  entries of order at least `-B₁`, and the same is true of `M(Y)⁻¹ = π^B (π^B M(Y))⁻¹`
  (`isOrdGe_inv_of_scale`, with the count `h(sB + d' - md) ≤ h(s+1)B ≤ B₁`, `trial_inv_count`);
* `isIntL_piPow_sum`: orders add in sums of products.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s h : ℕ}

/-- `π^{c+b} ∑ a_q x_q` is integral if `π^b a_q` and `π^c x_q` are. -/
theorem isIntL_piPow_sum {κ : Type*} [Fintype κ] {a x : κ → Laur D} {b c : ℤ}
    (ha : ∀ q, IsIntL (piPow b * a q)) (hx : ∀ q, IsIntL (piPow c * x q)) :
    IsIntL (piPow (c + b) * ∑ q, a q * x q) := by
  rw [Finset.mul_sum]
  refine isIntL_sum _ fun q _ => ?_
  have e : piPow (c + b) * (a q * x q) = (piPow b * a q) * (piPow c * x q) := by
    calc piPow (c + b) * (a q * x q) = piPow b * (piPow c * (a q * x q)) := by
          rw [← mul_assoc (piPow b), piPow_mul, add_comm b c]
      _ = piPow b * ((a q * piPow c) * x q) := by
          rw [← piPow_comm c (a q), mul_assoc (piPow c)]
      _ = (piPow b * a q) * (piPow c * x q) := by rw [mul_assoc (a q), mul_assoc]
  rw [e]
  exact isIntL_mul (ha q) (hx q)

/-- **Inverse orders** (any index type): if `N` is integral with `orddet N = d`, every entry of
`N⁻¹` has order at least `-d`. -/
theorem isOrdGe_inv {n : Type*} [Fintype n] [DecidableEq n] {N Ni : Matrix n n (Laur D)}
    (hN : IsIntMat N) {d : ℤ} (h : IsOrdDet N d) (hi : Ni * N = 1) : IsOrdGe Ni (-d) := by
  obtain ⟨P, Q, μ, ⟨-, P', hP', hPP', -⟩, ⟨-, Q', hQ', hQQ', -⟩, rfl, hsum⟩ := h.exists_nat hN
  set Δi : Matrix n n (Laur D) := diagonal fun i => piPow (-(μ i : ℤ))
  have hΔ : (diagonal fun i => (piPow (μ i : ℤ) : Laur D)) * Δi = 1 := by
    rw [diag_piPow_mul]
    simp only [add_neg_cancel, piPow_zero, diagonal_one]
  have hX : P * diagonal (fun i => piPow (μ i : ℤ)) * Q * (Q' * Δi * P') = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q', hQQ', Matrix.one_mul, ← Matrix.mul_assoc _ Δi, hΔ,
      Matrix.one_mul, hPP']
  have hNi : Ni = Q' * Δi * P' := by
    rw [← Matrix.one_mul (Q' * Δi * P'), ← hi, Matrix.mul_assoc, hX, Matrix.mul_one]
  have hle : ∀ i, (μ i : ℤ) ≤ d := fun i => by
    rw [← hsum]
    exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
  intro i j
  rw [neg_neg, hNi, Matrix.mul_apply, Finset.mul_sum]
  refine isIntL_sum _ fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine isIntL_sum _ fun m _ => ?_
  by_cases hmk : m = k
  · subst hmk
    have e : piPow d * (Q' i m * Δi m m * P' m j) =
        Q' i m * piPow (d + -(μ m : ℤ)) * P' m j := by
      simp only [Δi, diagonal_apply_eq]
      generalize Q' i m = q
      generalize P' m j = p
      rw [← piPow_mul, ← mul_assoc (piPow d), ← mul_assoc (piPow d), piPow_comm d q,
        mul_assoc q (piPow d)]
    rw [e]
    exact isIntL_mul (isIntL_mul (hQ' i m) (isIntL_piPow (by linarith [hle m]))) (hP' m j)
  · simp only [Δi, diagonal_apply_ne _ hmk, mul_zero, zero_mul]
    exact isIntL_zero

/-- **The inverse of the substitution**: if all entries of the square
`M` have order at least `-B` (`B ≥ 0`), `orddet M = e` and `|n| B + e ≤ B₁`, then all entries of
`M⁻¹` have order at least `-B₁`. -/
theorem isOrdGe_inv_of_scale {n : Type*} [Fintype n] [DecidableEq n] {M Mi : Matrix n n (Laur D)}
    {B B₁ e : ℤ} (hB : 0 ≤ B) (hM : IsOrdGe M (-B)) (he : IsOrdDet M e) (hi : Mi * M = 1)
    (hle : Fintype.card n * B + e ≤ B₁) : IsOrdGe Mi (-B₁) := by
  set N : Matrix n n (Laur D) := diagonal (fun _ => piPow B) * M
  have hN : IsIntMat N := fun i j => by
    simp only [N, diagonal_mul]; simpa using hM i j
  set Ni : Matrix n n (Laur D) := Mi * diagonal (fun _ => piPow (-B))
  have hNi : Ni * N = 1 := by
    simp only [Ni, N, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _), diag_piPow_mul]
    simp only [neg_add_cancel, piPow_zero, diagonal_one, Matrix.one_mul, hi]
  have hO := isOrdGe_inv hN (he.scale B) hNi
  intro i j
  have e1 : Mi i j = Ni i j * piPow B := by
    simp only [Ni, mul_diagonal, mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, mul_one]
  rw [neg_neg, e1]
  have e2 : piPow B₁ * (Ni i j * piPow B) =
      piPow (B₁ - (e + Fintype.card n * B)) * (piPow (e + Fintype.card n * B) * Ni i j) *
        piPow B := by
    rw [← mul_assoc, ← mul_assoc, piPow_mul, sub_add_cancel]
  rw [e2]
  have := hO i j
  rw [neg_neg] at this
  exact isIntL_mul (isIntL_mul (isIntL_piPow (by linarith)) this) (isIntL_piPow hB)

/-- **The count for the trial range**: `h(sB + δ) ≤ h(s+1)B ≤ (s+1)²B` when `|δ| ≤ B` and
`h ≤ s+1`. -/
theorem trial_inv_count {B δ : ℤ} {hh : ℕ} (hδ : |δ| ≤ B) (hh1 : hh ≤ s + 1) :
    ((s * hh : ℕ) : ℤ) * B + hh * δ ≤ (s + 1) ^ 2 * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg δ) hδ
  have h1 : δ ≤ B := le_trans (le_abs_self δ) hδ
  have h2 : (hh : ℤ) ≤ s + 1 := by exact_mod_cast hh1
  have h3 : (0 : ℤ) ≤ hh := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_right h2 hB,
    mul_nonneg (by positivity : (0 : ℤ) ≤ s) hB]

end Counting
