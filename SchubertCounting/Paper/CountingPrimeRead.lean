module

public import SchubertCounting.Paper.CountingPrimeThetaLift
public import SchubertCounting.Paper.CountingPrimeThetaZero
public import SchubertCounting.Paper.CountingPrimeThetaScalar

/-!
# Reading the scalar system from the leading data (soundness of the test at one prime)

`OptData.lead_read`: from the output of the leading-data test (the order `ℓ d` and
leading coefficient `χ_num/χ_den` of `det H_ℓ(θ)`, and the reductions `C_num/C_den` of
`E_{0,ℓ}(θ) H_ℓ(θ)⁻¹ Σ_ℓ`), when `χ(0) ≠ 0` and every `C_num/C_den` is regular at `θ = 0`: the
scalar determinant `det H_sc` has order exactly `d`, and every scalar numerator
`(E_sc adj(H_sc) Σ)_{uv}` vanishes below `d` with coefficient `[π^d] det H_sc · C(0)_{uv}` at `d`.
-/

@[expose] public section

namespace Counting

open Matrix Polynomial
open scoped Kronecker

namespace OptData

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F] (P : OptData k r s F)
variable {K : Type*} [Field K] [Algebra k K]

/-- The value at `θ = 0` of `c_num/c_den`, at the lowest degree of `c_den`. -/
noncomputable def atZeroQ (cn cd : K[X]) : K :=
  cn.coeff cd.natTrailingDegree / cd.coeff cd.natTrailingDegree

/-- **Reading the scalar system from the leading data.** -/
theorem lead_read {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) {χn χd : K[X]} (hχd : χd ≠ 0)
    {Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → K[X]} (hCd : ∀ u v, Cd u v ≠ 0) {d : ℤ}
    (hdet : (P.thetaPencil Z).det ≠ 0) (hord : (P.thetaPencil Z).det.order = ℓ * d)
    (hD : (P.thetaPencil Z).det.coeff (ℓ * d) =
      algebraMap _ (RatFunc K) χn / algebraMap _ (RatFunc K) χd)
    (hneg : ∀ u v, ∀ i < 0, ((P.thetaObs E0 e0 Z * (P.thetaPencil Z)⁻¹ *
        P.thetaSigma (K := K) (ℓ := ℓ)) u v).coeff i = 0)
    (h0 : ∀ u v, ((P.thetaObs E0 e0 Z * (P.thetaPencil Z)⁻¹ *
        P.thetaSigma (K := K) (ℓ := ℓ)) u v).coeff 0 =
        algebraMap _ (RatFunc K) (Cn u v) / algebraMap _ (RatFunc K) (Cd u v))
    (hreg : ∀ u v, ∀ i < (Cd u v).natTrailingDegree, (Cn u v).coeff i = 0)
    (hχ0 : χn.coeff χd.natTrailingDegree ≠ 0) :
    (P.scalarSq K).det ≠ 0 ∧ (∀ j < d, (P.scalarSq K).det.coeff j = 0) ∧
      (P.scalarSq K).det.coeff d ≠ 0 ∧
      ∀ u v, (∀ j < d, ((P.scalarObs K E0 e0 * adjugate (P.scalarSq K) * P.scalarSigma K) u v).coeff
          j = 0) ∧
        ((P.scalarObs K E0 e0 * adjugate (P.scalarSq K) * P.scalarSigma K) u v).coeff d =
          (P.scalarSq K).det.coeff d *
            atZeroQ (Cn (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)) (Cd (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)) := by
  have hmapH := P.thetaPencilP_map Z
  have hmapO := P.thetaObsP_map E0 e0 Z
  have hmapS := P.thetaSigmaP_map (K := K) (ℓ := ℓ)
  have hlow : ∀ j < (ℓ : ℤ) * d, (((P.thetaPencilP Z).map toRatL).det).coeff j = 0 := by
    intro j hj
    rw [hmapH]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; exact hj)
  have hD' : (((P.thetaPencilP Z).map toRatL).det).coeff (ℓ * d) =
      algebraMap _ (RatFunc K) χn / algebraMap _ (RatFunc K) χd := by rw [hmapH]; exact hD
  have hdet' : ((P.thetaPencilP Z).map toRatL).det ≠ 0 := by rw [hmapH]; exact hdet
  obtain ⟨hd1, -, hd3⟩ := theta_det_read (P.thetaPencilP Z) hχd hlow hD'
  rw [P.thetaPencilP_zero Z] at hd1 hd3
  have hw : χd.coeff χd.natTrailingDegree ≠ 0 := by
    rw [← trailingCoeff]; exact trailingCoeff_ne_zero.2 hχd
  set c₀ := χn.coeff χd.natTrailingDegree / χd.coeff χd.natTrailingDegree
  have hc₀ : c₀ ≠ 0 := div_ne_zero hχ0 hw
  have hdetD : ((P.scalarSq K ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K))).det).coeff
      (ℓ * d) = c₀ := by
    rw [eq_div_iff hw]; exact hd3
  have hnum := fun u v => theta_num_read (P.thetaPencilP Z) (P.thetaObsP E0 e0 Z)
    (P.thetaSigmaP (K := K) (ℓ := ℓ)) hχd (hCd u v) hdet' hlow hD'
    (by rw [hmapO, hmapH, hmapS]; exact hneg u v) (by rw [hmapO, hmapH, hmapS]; exact h0 u v)
    (hreg u v)
  simp only [P.thetaPencilP_zero Z, P.thetaObsP_zero E0 e0 Z, P.thetaSigmaP_zero] at hnum
  refine scalar_read hℓ (P.scalarSq K) (P.scalarObs K E0 e0) (P.scalarSigma K) hc₀ hd1 hdetD
    (fun u v => (hnum (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)).1) (fun u v => ?_)
  have h := (hnum (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)).2
  have hw' : (Cd (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)).coeff
      (Cd (u, ⟨0, hℓ⟩) (v, ⟨0, hℓ⟩)).natTrailingDegree ≠ 0 := by
    rw [← trailingCoeff]; exact trailingCoeff_ne_zero.2 (hCd _ _)
  rw [← eq_div_iff (mul_ne_zero hw hw')] at h
  rw [h, atZeroQ, mul_div_mul_comm]

end OptData

end Counting
