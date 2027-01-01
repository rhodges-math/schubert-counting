module

public import SchubertCounting.Paper.CountingPerturbThirdFlagFrac

/-! # The relative blocks of `τ` are Gauss integral

Each `τ_k` is the Schur complement of the corner of size `k − 1` in that of size `k`, so the
relative blocks of `τ` also have normalized corner denominators, and their integral Taylor
coefficients give integral numerators. Zero-based: `τ_k = (U⁻¹ g)_{n-1-k, k}`
(`tau_eq_invU_mul`), and row `n - 1 - k` of `U⁻¹` has the corner determinant of size `k` as
denominator (`corner_mul_reprH_mem`). So the relative entries `τ₀_k⁻¹ τ_k` are `N / D` with `D`
the normalized corner determinant (integral, constant term `1`) and, by the integral Taylor
coefficients of the relative blocks of `τ` (`tau_pert`) and the Taylor–Gauss bridge, `N` integral
(`exists_tau_presentation`).
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

/-- `τ_k` is the entry `(n - 1 - k, k)` of `U⁻¹ g`. -/
theorem tau_eq_invU_mul {Q : Type*} [Ring Q] {n : ℕ} {U τ V W g : Matrix (Fin n) (Fin n) Q}
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V) (hg : g = U * permBlock Fin.revPerm * τ * V)
    (hW : W * U = 1) (k : Fin n) : τ k k = (W * g) (Fin.revPerm k) k := by
  have e : W * g = permBlock Fin.revPerm * (τ * V) := by
    rw [hg, show W * (U * permBlock Fin.revPerm * τ * V) =
      W * U * (permBlock Fin.revPerm * (τ * V)) by simp only [Matrix.mul_assoc], hW,
      Matrix.one_mul]
  rw [e, permBlock_mul_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.revPerm_apply,
    Fin.rev_rev, IsUpper.mul_apply_self hτ.inUpperBorel.1 hV.1, hV.2, mul_one]

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] [Fintype σ]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- **The relative entries of `τ` are Gauss integral**: for the perturbed target
`g(B)` with polynomial blocks, `τ₀_k⁻¹ τ_k` has entries `N / D` with `N`, `D` polynomials, `D`
integral of constant term `1` (a normalized corner determinant) and `N` integral. -/
theorem exists_tau_presentation {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial σ K)}
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
    {U₀ τ₀ V₀ : Matrix (Fin n) (Fin n) K} (hU₀ : IsUpperUni U₀) (hτ₀ : IsDiagUnit τ₀)
    (hV₀ : IsUpperUni V₀) (hT₀ : T = U₀ * permBlock Fin.revPerm * τ₀ * V₀)
    {U τ V W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))}
    (hU : IsUpperUni U) (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hg : pertTarget T (coeBlk Bp) = U * permBlock Fin.revPerm * τ * V)
    (hW : IsUpperUni W) (hWU : W * U = 1) {k : ℕ} (hk : k + 1 ≤ n) (a b : Fin h) :
    ∃ N D : MvPolynomial σ K, D.coeff 0 = 1 ∧ 0 ≤ gaussVal v D ∧ 0 ≤ gaussVal v N ∧
      C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * τ ⟨k, by omega⟩ ⟨k, by omega⟩ a b *
        (D : MvPowerSeries σ K) = (N : MvPowerSeries σ K) := by
  set g := pertTarget T (coeBlk Bp)
  set kk : Fin n := ⟨k, by omega⟩
  have hd : ∀ j (hj : j ≤ n), IsUnit (cornerDet g j hj) := fun j hj =>
    isUnit_det_corner_pert hT (coeBlk_int hBi) (coeBlk_const hB0) j hj
  have hgS : ∀ r c a b, g r c a b ∈ polySub σ K := pertTarget_mem_polySub
  have hrow : rowDen g (Fin.revPerm kk) = cornerDet g k (by omega) := by
    simp only [rowDen, Fin.revPerm_apply, Fin.val_rev, kk]
    congr 1
    omega
  obtain ⟨p', hp'⟩ := corner_mul_reprH_mem (polySub σ K) hτ hV hg hW hWU hgS hd g hgS
    (Fin.revPerm kk) kk a b
  rw [hrow, ← tau_eq_invU_mul hτ hV hg hWU kk] at hp'
  obtain ⟨pd, hpd⟩ : cornerDet g k (by omega) ∈ polySub σ K :=
    det_mem_subring _ _ fun x y => hgS _ _ _ _
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hp' hpd
  obtain ⟨hc, hcint⟩ := normCorner_mem hT hBi hB0 k (by omega)
  set c := constantCoeff (cornerDet g k (by omega))
  set D : MvPolynomial σ K := MvPolynomial.C c⁻¹ * pd
  have hDc : (D : MvPowerSeries σ K) = C c⁻¹ * cornerDet g k (by omega) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, hpd]
  have hD0 : D.coeff 0 = 1 := by
    rw [← constCoeff_coe_poly, hDc, map_mul, constantCoeff_C, inv_mul_cancel₀ hc]
  have hDi : 0 ≤ gaussVal v D := by
    rw [← coe_mem_intSeries_iff, hDc]
    exact hcint
  set N : MvPolynomial σ K := MvPolynomial.C ((τ₀ kk kk)⁻¹ * c⁻¹) * p'
  have hkey : C (τ₀ kk kk)⁻¹ * τ kk kk a b * (D : MvPowerSeries σ K) =
      (N : MvPowerSeries σ K) := by
    rw [hDc, MvPolynomial.coe_mul, MvPolynomial.coe_C, hp', map_mul]
    ring
  refine ⟨N, D, hD0, hDi, ?_, hkey⟩
  have hT' : taylorSeries N D = C (τ₀ kk kk)⁻¹ * τ kk kk a b := by
    rw [taylorSeries, ← hkey, mul_assoc, MvPowerSeries.mul_inv_cancel _
      (by rw [constCoeff_coe_poly, hD0]; exact one_ne_zero), mul_one]
  rw [← taylor_mem_iff_gaussVal hDi hD0, hT']
  exact tau_pert hT (coeBlk_int hBi) (coeBlk_const hB0) hU₀ hτ₀ hV₀ hT₀ hU hτ hV hg hk a b

end Counting
