module

public import SchubertCounting.Paper.CountingPerturbFactorMap

/-! # The blocks of the third chart

The relative block of an observation has constant term `I_h`, and its inverse enjoys the same
conclusions; the products and inverses reading the parameters give the result for `ζ`. By the
recovery of the parameters from the flag (`chartMatrix_recover`) each parameter of the third chart
is `ζ_j = O₁⁻¹ O₂` for two observations. If the relative blocks `o_k⁻¹ O_k` are integral with
constant term `I_h`, then so is the inverse of the first (`inv_blk_mem`), and the relative block
`ζ_j / ζ_j(0)` of the quotient, `ζ_j(0) = o₁⁻¹ o₂`, has integral Taylor coefficients
(`ratio_rel_mem`).
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
  {v : AddValuation K Γ₀} {h : ℕ}

/-- A block of power series with constant term `I_h` is a unit. -/
theorem isUnit_blk_of_const {P : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hP0 : P.map constantCoeff = 1) : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
    RingHom.mapMatrix_apply, hP0, Matrix.det_one]
  exact isUnit_one

/-- **The inverse of an integral block with constant term `I_h` is integral.** -/
theorem inv_blk_mem {P : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hP : ∀ i l, P i l ∈ intSeries v σ) (hP0 : P.map constantCoeff = 1) (i l : Fin h) :
    Ring.inverse P i l ∈ intSeries v σ := by
  have hd0 : constantCoeff P.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hP0, Matrix.det_one]
  have hdi : P.det ∈ intSeries v σ := det_mem_subring _ _ hP
  have hinv : Ring.inverse P.det = P.det⁻¹ :=
    ring_inverse_eq (MvPowerSeries.mul_inv_cancel _ (by rw [hd0]; exact one_ne_zero))
      (MvPowerSeries.inv_mul_cancel _ (by rw [hd0]; exact one_ne_zero))
  rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact (intSeries v σ).mul_mem (inv_mem_intSeries hdi (by rw [hd0, AddValuation.map_one]))
    (adjugate_mem_subring _ _ hP i l)

/-- The ring inverse of a scalar multiple. -/
theorem ringInverse_C_smul {P : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)} (hP : IsUnit P)
    {c : K} (hc : c ≠ 0) : Ring.inverse ((C c : MvPowerSeries σ K) • P) =
      (C c⁻¹ : MvPowerSeries σ K) • Ring.inverse P := by
  refine ring_inverse_eq ?_ ?_
  · rw [Matrix.smul_mul, Matrix.mul_smul, Ring.mul_inverse_cancel _ hP, smul_smul, ← map_mul,
      mul_inv_cancel₀ hc, map_one, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Ring.inverse_mul_cancel _ hP, smul_smul, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_smul]

/-- **The relative block of a quotient of observations** (the bound for `ζ`): if `o_k⁻¹ P_k` are
integral with constant term `I_h`, then `(o₁⁻¹ o₂)⁻¹ P₁⁻¹ P₂` is integral. -/
theorem ratio_rel_mem {P₁ P₂ : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)} {o₁ o₂ : K}
    (ho₁ : o₁ ≠ 0) (ho₂ : o₂ ≠ 0) (h₁ : ∀ i l, C o₁⁻¹ * P₁ i l ∈ intSeries v σ)
    (h₂ : ∀ i l, C o₂⁻¹ * P₂ i l ∈ intSeries v σ) (h₁0 : P₁.map constantCoeff = o₁ • 1)
    (i l : Fin h) :
    C (o₁⁻¹ * o₂)⁻¹ * (Ring.inverse P₁ * P₂) i l ∈ intSeries v σ := by
  have hQ0 : ((C o₁⁻¹ : MvPowerSeries σ K) • P₁).map constantCoeff = 1 := by
    ext a b
    have := congrFun (congrFun h₁0 a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [map_mul, constantCoeff_C, this, ← mul_assoc, inv_mul_cancel₀ ho₁, one_mul]
  set Q₁ := (C o₁⁻¹ : MvPowerSeries σ K) • P₁
  set Q₂ := (C o₂⁻¹ : MvPowerSeries σ K) • P₂
  have hP₁ : P₁ = (C o₁ : MvPowerSeries σ K) • Q₁ := by
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ ho₁, map_one, one_smul]
  have hP₂ : P₂ = (C o₂ : MvPowerSeries σ K) • Q₂ := by
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ ho₂, map_one, one_smul]
  have e : C (o₁⁻¹ * o₂)⁻¹ * (Ring.inverse P₁ * P₂) i l = (Ring.inverse Q₁ * Q₂) i l := by
    rw [hP₁, hP₂, ringInverse_C_smul (isUnit_blk_of_const hQ0) ho₁, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_inv, inv_inv]
    have : o₁ * o₂⁻¹ * o₁⁻¹ * o₂ = 1 := by field_simp
    rw [this, map_one, one_mul]
  rw [e, Matrix.mul_apply]
  exact Subring.sum_mem _ fun m _ => (intSeries v σ).mul_mem
    (inv_blk_mem (fun a b => by simpa [Q₁] using h₁ a b) hQ0 i m) (by simpa [Q₂] using h₂ m l)

end Counting
