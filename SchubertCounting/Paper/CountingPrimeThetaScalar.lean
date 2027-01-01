module

public import SchubertCounting.Paper.CountingPrimeTheta
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The scalar square at θ = 0 (soundness of the test at one prime)

At `θ = 0` the substitution `U_i(θ)` is the identity, so the evaluated square is
`H_ℓ(0) = H_sc ⊗ I_ℓ` for the scalar square `H_sc` (and likewise `E_{0,ℓ}(0)`, `Σ_ℓ`). Then
`det H_ℓ(0) = Δ^ℓ` and `𝒩_ℓ(0) = Δ^{ℓ-1}(𝒩 ⊗ I_ℓ)` (`det_kron_one`,
`obs_adj_kron_apply`; the second identity is proved for an invertible scalar square, as in the
text).

`scalar_read`: if `Δ^ℓ` has no terms below `ℓδ` and coefficient `c₀ ≠ 0` at `ℓδ`, and the diagonal
blocks of `𝒩_ℓ(0)` have no terms below `ℓδ` and coefficient `c₀ c` at `ℓδ`, then `Δ ≠ 0` has
order `δ`, and `𝒩` has no terms below `δ` and coefficient `([π^δ] Δ) c` at `δ`.
-/

@[expose] public section

namespace Counting

open Matrix
open scoped Kronecker

variable {L : Type*} [Field L] {ιs ιo ιc : Type*} [Fintype ιs] [DecidableEq ιs]

/-- For an invertible square, `E adj(A) Σ = det(A) · E A⁻¹ Σ`, entrywise. -/
theorem obs_adj_apply (A : Matrix ιs ιs L) (hA : A.det ≠ 0) (O : Matrix ιo ιs L)
    (S : Matrix ιs ιc L) (u : ιo) (v : ιc) :
    (O * adjugate A * S) u v = A.det * (O * A⁻¹ * S) u v := by
  have hadj : adjugate A = A.det • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hA, one_smul]
  rw [hadj]
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [Fintype ιs] [DecidableEq ιs] in
variable [Fintype ιs] [DecidableEq ιs] in
/-- **The scalar specialization, first identity**: `det(A ⊗ I_ℓ) = det(A)^ℓ`. -/
theorem det_kron_one {ℓ : ℕ} (A : Matrix ιs ιs L) :
    (A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) L)).det = A.det ^ ℓ := by
  rw [Matrix.det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin]

/-- **The scalar specialization, second identity**: for an invertible square `A`,
`(E ⊗ I) adj(A ⊗ I) (Σ ⊗ I) = det(A)^{ℓ-1} (E adj(A) Σ ⊗ I)`, entrywise. -/
theorem obs_adj_kron_apply {ℓ : ℕ} (hℓ : 0 < ℓ) (A : Matrix ιs ιs L) (hA : A.det ≠ 0)
    (O : Matrix ιo ιs L) (S : Matrix ιs ιc L) (u : ιo) (v : ιc) (α β : Fin ℓ) :
    ((O ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) L)) * adjugate (A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) L)) *
      (S ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) L)) : Matrix (ιo × Fin ℓ) (ιc × Fin ℓ) L) (u, α) (v, β) =
      A.det ^ (ℓ - 1) * ((O * adjugate A * S) u v * (1 : Matrix (Fin ℓ) (Fin ℓ) L) α β) := by
  have hA' : (A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) L)).det ≠ 0 := by
    rw [det_kron_one]; exact pow_ne_zero _ hA
  rw [obs_adj_apply _ hA', obs_adj_apply _ hA, Matrix.inv_kronecker, inv_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
    Matrix.kroneckerMap_apply, det_kron_one]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- Powers of a series vanishing below `o`: `x^k` vanishes below `k o`, with coefficient
`(x_o)^k` at `k o`. -/
theorem pow_coeff_low {x : LaurentSeries L} {o : ℤ} (hx : ∀ u < o, x.coeff u = 0) (k : ℕ) :
    (∀ u < k * o, (x ^ k).coeff u = 0) ∧ (x ^ k).coeff (k * o) = x.coeff o ^ k := by
  induction k with
  | zero =>
    refine ⟨fun u hu => ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul] at hu
      simp [HahnSeries.coeff_one, hu.ne]
    · simp
  | succ k ih =>
    have h := hahn_coeff_mul_low ih.1 hx
    have e : ((k + 1 : ℕ) : ℤ) * o = k * o + o := by push_cast; ring
    rw [pow_succ, e]
    exact ⟨h.1, by rw [h.2, ih.2, pow_succ]⟩

/-- **Reading `Δ` and `𝒩` from the square at θ = 0** (soundness of the test at one prime). -/
theorem scalar_read {ℓ : ℕ} (hℓ : 0 < ℓ) (A : Matrix ιs ιs (LaurentSeries L))
    (O : Matrix ιo ιs (LaurentSeries L)) (S : Matrix ιs ιc (LaurentSeries L)) {δ : ℤ} {c₀ : L}
    (hc₀ : c₀ ≠ 0)
    (hdet : ∀ j < ℓ * δ, ((A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))).det).coeff j = 0)
    (hdetD : ((A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))).det).coeff (ℓ * δ) = c₀)
    {c : ιo → ιc → L}
    (hnum : ∀ (u : ιo) (v : ιc), ∀ j < ℓ * δ,
      (((O ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))) *
        adjugate (A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))) *
        (S ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))) :
          Matrix (ιo × Fin ℓ) (ιc × Fin ℓ) (LaurentSeries L)) (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)).coeff j
        = 0)
    (hnumD : ∀ (u : ιo) (v : ιc),
      (((O ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))) *
        adjugate (A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))) *
        (S ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries L))) :
          Matrix (ιo × Fin ℓ) (ιc × Fin ℓ) (LaurentSeries L)) (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)).coeff
        (ℓ * δ) = c₀ * c u v) :
    A.det ≠ 0 ∧ (∀ j < δ, A.det.coeff j = 0) ∧ A.det.coeff δ ≠ 0 ∧
      ∀ u v, (∀ j < δ, ((O * adjugate A * S) u v).coeff j = 0) ∧
        ((O * adjugate A * S) u v).coeff δ = A.det.coeff δ * c u v := by
  rw [det_kron_one] at hdet hdetD
  have hA : A.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ.ne', HahnSeries.coeff_zero] at hdetD
    exact hc₀ hdetD.symm
  set Δ := A.det with hΔ
  have ho : Δ.coeff Δ.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hA
  have hlo : ∀ u < Δ.order, Δ.coeff u = 0 := fun u hu => HahnSeries.coeff_eq_zero_of_lt_order hu
  have hp := pow_coeff_low hlo ℓ
  have hℓz : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hoδ : Δ.order = δ := by
    rcases lt_trichotomy Δ.order δ with h | h | h
    · exact absurd (hp.2 ▸ hdet _ (mul_lt_mul_of_pos_left h hℓz)) (pow_ne_zero _ ho)
    · exact h
    · exact absurd (hdetD ▸ hp.1 _ (mul_lt_mul_of_pos_left h hℓz)) (Ne.symm hc₀ ∘ Eq.symm)
  rw [hoδ] at ho hlo hp
  refine ⟨hA, hlo, ho, fun u v => ?_⟩
  have hentry := obs_adj_kron_apply hℓ A hA O S u v ⟨0, hℓ⟩ ⟨0, hℓ⟩
  rw [one_apply_eq, mul_one] at hentry
  have hnum' := hnum u v
  have hnumD' := hnumD u v
  rw [hentry] at hnum' hnumD'
  have hq := pow_coeff_low hlo (ℓ - 1)
  have e : ((ℓ - 1 : ℕ) : ℤ) * δ + δ = ℓ * δ := by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    push_cast; ring
  have hN : ∀ j < δ, ((O * adjugate A * S) u v).coeff j = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨j, hj, hjne⟩ := hne
    set N := (O * adjugate A * S) u v
    have hN0 : N ≠ 0 := fun h => hjne (by rw [h, HahnSeries.coeff_zero])
    have hord : N.order < δ := lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hjne) hj
    have hl := hahn_coeff_mul_low hq.1
      (fun w hw => HahnSeries.coeff_eq_zero_of_lt_order hw : ∀ w < N.order, N.coeff w = 0)
    have := hnum' (((ℓ - 1 : ℕ) : ℤ) * δ + N.order) (by rw [← e]; omega)
    rw [hl.2, hq.2] at this
    exact mul_ne_zero (pow_ne_zero _ ho) (HahnSeries.coeff_order_eq_zero.not.mpr hN0) this
  refine ⟨hN, ?_⟩
  have hl := hahn_coeff_mul_low hq.1 hN
  rw [e, hnumD', hq.2] at hl
  have hc : c₀ = Δ.coeff δ ^ (ℓ - 1) * Δ.coeff δ := by
    rw [← hdetD, hp.2, ← pow_succ, Nat.sub_add_cancel hℓ]
  rw [hc, mul_assoc] at hl
  exact (mul_left_cancel₀ (pow_ne_zero _ ho) hl.2).symm

end Counting
