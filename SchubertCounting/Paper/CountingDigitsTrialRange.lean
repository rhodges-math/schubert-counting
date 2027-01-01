module

public import SchubertCounting.Paper.CountingDigitsInteriorEnlarge

/-!
# Tools for the range in trial coordinates

The integral square `π^B M(Y)` has determinant order at most `B₁`; all its diagonal orders in
integral elimination are nonnegative and add to at most `B₁`, so its inverse has entries of order
at least `-B₁`. There are at most `2s` factors, each of order at least `-B₁` entrywise, so both
lattices are contained in `π^{-2sB₁}𝒪^s`.

* `isIntMat_piDiag_inv`: for an integral square `N` with `orddet N = d`, `π^d N⁻¹` is integral.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- **Inverse orders.** If `N` is integral with `orddet N = d` and `N⁻¹ N = 1`, then every entry of
`N⁻¹` has order at least `-d`: `π^d N⁻¹` is integral. -/
theorem isIntMat_piDiag_inv {N Ni : Matrix (Fin s) (Fin s) (Laur D)} (hN : IsIntMat N) {d : ℤ}
    (h : IsOrdDet N d) (hi : Ni * N = 1) :
    IsIntMat ((diagonal fun _ => (piPow d : Laur D)) * Ni) := by
  obtain ⟨P, Q, μ, ⟨-, P', hP', hPP', -⟩, ⟨-, Q', hQ', hQQ', -⟩, rfl, hsum⟩ := h.exists_nat hN
  set Δi : Matrix (Fin s) (Fin s) (Laur D) := diagonal fun i => piPow (-(μ i : ℤ))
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
  have e : (diagonal fun _ => (piPow d : Laur D)) * Ni =
      Q' * (diagonal fun i => (piPow (d + -(μ i : ℤ)) : Laur D)) * P' := by
    rw [hNi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, piDiag_comm, Matrix.mul_assoc Q',
      diag_piPow_mul (fun _ => d) (fun i => -(μ i : ℤ))]
  rw [e]
  exact isIntMat_mul (isIntMat_mul hQ' (isIntMat_diag_piPow fun i => by linarith [hle i])) hP'

end Counting
