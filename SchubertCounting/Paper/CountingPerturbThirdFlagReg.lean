module

public import SchubertCounting.Paper.CountingPerturbTaylorRegTarget
public import SchubertCounting.Paper.CountingPerturbThirdFlagObs

/-! # Normalized denominators over `RegRing σ K`

The denominators of the bound on the prefix fractions are computed over the ring `RegRing σ K`
of rational functions regular at `0`, where the perturbed target `regTarget g B` factors.

* `exists_norm_poly`: a polynomial `y` whose Taylor expansion has constant term `c ≠ 0` and is
  integral after division by `c` gives the normalized polynomial `c⁻¹ y`, integral of constant
  term `1` (normalization by the constant term).
* `gaussValFrac_toFrac_eq`: an element with a presentation `x · D = N`, `D` integral of constant
  term `1`, whose Taylor expansion divided by its constant term `a` is integral, has Gauss value
  `ν a` (the numerator is integral and has constant term one, so both polynomials are Gauss
  units).
* `exists_rowDen_norm`, `exists_prefix_norm`: the normalized corner determinants, and the
  normalized products `Δ_{ℓ,I} ∏_s d_{n-1-I_s}^h` of a prefix determinant with its corner
  denominators, under the hypothesis that the prefix fraction has integral Taylor coefficients.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] [Fintype σ]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- The polynomials inside `RegRing σ K`. -/
noncomputable abbrev polyReg (σ K : Type*) [Field K] : Subring (RegRing σ K) :=
  (algebraMap (MvPolynomial σ K) (RegRing σ K)).range

/-- **Normalization by the constant term.** -/
theorem exists_norm_poly {y : RegRing σ K} (hy : y ∈ polyReg σ K) {c : K} (hc : c ≠ 0)
    (h0 : constantCoeff (toSeries y) = c) (hint : C c⁻¹ * toSeries y ∈ intSeries v σ) :
    ∃ D : MvPolynomial σ K, D.coeff 0 = 1 ∧ 0 ≤ gaussVal v D ∧
      algebraMap (MvPolynomial σ K) (RegRing σ K) D =
        algebraMap (MvPolynomial σ K) (RegRing σ K) (MvPolynomial.C c⁻¹) * y := by
  obtain ⟨p, rfl⟩ := hy
  rw [toSeries_algebraMap, constCoeff_coe_poly] at h0
  rw [toSeries_algebraMap] at hint
  refine ⟨MvPolynomial.C c⁻¹ * p, ?_, ?_, map_mul _ _ _⟩
  · rw [MvPolynomial.coeff_C_mul, h0, inv_mul_cancel₀ hc]
  · rw [← coe_mem_intSeries_iff, MvPolynomial.coe_mul, MvPolynomial.coe_C]
    exact hint

/-- In a linearly ordered group with top, `x + a = b + a` with `a ≠ ⊤` gives `x = b`. -/
theorem add_right_cancel_of_ne_top {x a b : Γ₀} (ha : a ≠ ⊤) (h : x + a = b + a) : x = b := by
  rw [← LinearOrderedAddCommGroupWithTop.add_neg_cancel_right_of_ne_top ha x, h,
    LinearOrderedAddCommGroupWithTop.add_neg_cancel_right_of_ne_top ha]

/-- The Gauss value of a constant. -/
theorem gaussValFrac_algebraMap_const (c : K) :
    gaussValFrac σ v (algebraMap K (FractionRing (MvPolynomial σ K)) c) = v c := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K), MvPolynomial.algebraMap_eq,
    gaussValFrac_algebraMap, gaussVal_C]

/-- **The Gauss value of an element from its normalized Taylor expansion.** -/
theorem gaussValFrac_toFrac_eq {x : RegRing σ K} {a : K} (ha : a ≠ 0)
    {N D : MvPolynomial σ K} (hD : 0 ≤ gaussVal v D) (hD0 : D.coeff 0 = 1)
    (hx : x * algebraMap _ _ D = algebraMap _ _ N)
    (hint : C a⁻¹ * toSeries x ∈ intSeries v σ) (h0 : constantCoeff (toSeries x) = a) :
    gaussValFrac σ v (toFrac x) = v a := by
  have hN0 : N.coeff 0 = a := by
    have e := congrArg (fun y => constantCoeff (toSeries y)) hx
    simp only [map_mul, toSeries_algebraMap, constCoeff_coe_poly, h0, hD0, mul_one] at e
    exact e.symm
  set N' := MvPolynomial.C a⁻¹ * N
  have hx' : (algebraMap (MvPolynomial σ K) (RegRing σ K) (MvPolynomial.C a⁻¹) * x) *
      algebraMap _ _ D =
      algebraMap _ _ N' := by
    rw [mul_assoc, hx, ← map_mul]
  have hN'0 : N'.coeff 0 = 1 := by
    rw [MvPolynomial.coeff_C_mul, hN0, inv_mul_cancel₀ ha]
  have hT : taylorSeries N' D ∈ intSeries v σ := by
    rw [← toSeries_eq_taylor (by rw [hD0]; exact one_ne_zero) hx', map_mul,
      toSeries_algebraMap, MvPolynomial.coe_C]
    exact hint
  have h1 := gaussValFrac_eq_zero_of_taylor hD hD0 hN'0 hT
  rw [← toFrac_eq_mk' _ hx', map_mul, toFrac_algebraMap, AddValuation.map_mul,
    gaussValFrac_algebraMap, gaussVal_C, AddValuation.map_inv] at h1
  have hva : v a ≠ ⊤ := by
    rw [ne_eq, AddValuation.top_iff]
    exact ha
  refine add_right_cancel_of_ne_top (a := -v a) ?_ ?_
  · rwa [ne_eq, LinearOrderedAddCommGroupWithTop.neg_eq_top]
  · rw [LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top hva, add_comm, h1]

section Factor

variable {T : Matrix (Fin n) (Fin n) K}
  {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial σ K)}

omit [Fintype σ] in
/-- The entries of `regTarget` are polynomials. -/
theorem regTarget_mem (r c : Fin n) (a b : Fin h) : regTarget T Bp r c a b ∈ polyReg σ K := by
  simp only [regTarget, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  exact (polyReg σ K).mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩

omit [Fintype σ] in
/-- The entries of `X ⊗ I_h` over `RegRing σ K` are polynomials. -/
theorem regScalar_mem (Xs : Matrix (Fin n) (Fin n) K) (r c : Fin n) (a b : Fin h) :
    regScalar (σ := σ) Xs r c a b ∈ polyReg σ K := by
  simp only [regScalar, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  refine (polyReg σ K).mul_mem ⟨_, rfl⟩ ?_
  split_ifs
  · exact (polyReg σ K).one_mem
  · exact (polyReg σ K).zero_mem

variable (hT : IsMongeTarget v T) (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
  (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
include hT hBi hB0

/-- **The normalized corner determinants over `RegRing σ K`**: `d_{n-1-i} = c_i D_i` with `D_i`
integral of constant term `1`, `c_i ≠ 0` the constant term. -/
theorem exists_rowDen_norm (i : Fin n) :
    ∃ D : MvPolynomial σ K, constantCoeff (toSeries (rowDen (regTarget T Bp) i)) ≠ 0 ∧
      D.coeff 0 = 1 ∧ 0 ≤ gaussVal v D ∧
      algebraMap (MvPolynomial σ K) (RegRing σ K) D =
        algebraMap (MvPolynomial σ K) (RegRing σ K)
          (MvPolynomial.C (constantCoeff (toSeries (rowDen (regTarget T Bp) i)))⁻¹) *
          rowDen (regTarget T Bp) i := by
  have e : toSeries (rowDen (regTarget T Bp) i) =
      cornerDet (pertTarget T (coeBlk Bp)) (n - 1 - i.val) (by omega) := by
    rw [rowDen, map_cornerDet, regTarget_map_toSeries]
  obtain ⟨hc, hint⟩ := normCorner_mem hT hBi hB0 (n - 1 - i.val) (by omega)
  rw [← e] at hc hint
  obtain ⟨D, h1, h2, h3⟩ := exists_norm_poly (det_mem_subring _ _ fun x y => regTarget_mem _ _ _ _)
    hc rfl hint
  exact ⟨D, hc, h1, h2, h3⟩

/-- **The normalized prefix determinants over `RegRing σ K`**: if the prefix fraction
`Δ_{ℓ,I} / Δ_{ℓ,I}(0)` has integral Taylor coefficients, then `Δ_{ℓ,I} ∏_s d_{n-1-I_s}^h` is a
nonzero constant times a polynomial `D₁` integral of constant term `1`, and `Δ_{ℓ,I}` has a
presentation `Δ · D = N` with `D` integral of constant term `1`. -/
theorem exists_prefix_norm {UA τA VA : Matrix (Fin n) (Fin n)
      (Matrix (Fin h) (Fin h) (RegRing σ K))}
    (hf : IsFactor (regTarget T Bp) UA τA VA) (Xs : Matrix (Fin n) (Fin n) K) {ℓ : ℕ}
    (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n)
    (h0 : constantCoeff (toSeries (prefixDet (reprH (regTarget T Bp) (regScalar Xs)) hℓ I)) ≠ 0)
    (hint : C (constantCoeff
        (toSeries (prefixDet (reprH (regTarget T Bp) (regScalar Xs)) hℓ I)))⁻¹ *
      toSeries (prefixDet (reprH (regTarget T Bp) (regScalar Xs)) hℓ I) ∈ intSeries v σ) :
    (∃ κ : K, κ ≠ 0 ∧ ∃ D : MvPolynomial σ K, D.coeff 0 = 1 ∧ 0 ≤ gaussVal v D ∧
      algebraMap (MvPolynomial σ K) (RegRing σ K) D =
        algebraMap (MvPolynomial σ K) (RegRing σ K) (MvPolynomial.C κ) *
          (prefixDet (reprH (regTarget T Bp) (regScalar Xs)) hℓ I *
            ∏ s, rowDen (regTarget T Bp) (I s) ^ h)) ∧
    ∃ N D : MvPolynomial σ K, D.coeff 0 = 1 ∧ 0 ≤ gaussVal v D ∧
      prefixDet (reprH (regTarget T Bp) (regScalar Xs)) hℓ I *
        algebraMap (MvPolynomial σ K) (RegRing σ K) D =
          algebraMap (MvPolynomial σ K) (RegRing σ K) N := by
  set gA := regTarget T Bp
  set H := reprH gA (regScalar (σ := σ) (h := h) Xs)
  set δ := prefixDet H hℓ I
  set Δ0 := constantCoeff (toSeries δ)
  set φ : K →+* RegRing σ K := (algebraMap (MvPolynomial σ K) (RegRing σ K)).comp MvPolynomial.C
  obtain ⟨hWu, hWl, -⟩ := hf.1.ringInverse
  have hH : H = Ring.inverse UA * regScalar Xs := reprH_eq hf _
  have hd : ∀ k (hk : k ≤ n), IsUnit (cornerDet gA k hk) := isUnit_cornerDet_reg hT hBi hB0
  have hP : δ * ∏ s, rowDen gA (I s) ^ h ∈ polyReg σ K := by
    have := det_prefix_mul_mem (polyReg σ K) hf.2.1 hf.2.2.1 hf.2.2.2 hWu hWl regTarget_mem hd
      (regScalar Xs) (regScalar_mem Xs) hℓ I
    rw [← hH] at this
    exact this
  choose Dr hc hDr0 hDri hDre using fun i => exists_rowDen_norm hT hBi hB0 i
  set c : Fin n → K := fun i => constantCoeff (toSeries (rowDen gA i))
  have hcs : ∀ i, C (c i)⁻¹ * toSeries (rowDen gA i) ∈ intSeries v σ := fun i => by
    have e := congrArg toSeries (hDre i)
    rw [toSeries_algebraMap, map_mul, toSeries_algebraMap, MvPolynomial.coe_C] at e
    rw [← e, coe_mem_intSeries_iff]
    exact hDri i
  set a : K := Δ0 * ∏ s, c (I s) ^ h
  have ha : a ≠ 0 := mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (hc _))
  have hPa : constantCoeff (toSeries (δ * ∏ s, rowDen gA (I s) ^ h)) = a := by
    simp only [map_mul, map_prod, map_pow, a, Δ0, c]
  have hinv : a⁻¹ = Δ0⁻¹ * ∏ s, (c (I s))⁻¹ ^ h := by
    simp only [a, mul_inv, Finset.prod_inv_distrib, inv_pow]
  have hPi : C a⁻¹ * toSeries (δ * ∏ s, rowDen gA (I s) ^ h) ∈ intSeries v σ := by
    have e : C a⁻¹ * toSeries (δ * ∏ s, rowDen gA (I s) ^ h) =
        (C Δ0⁻¹ * toSeries δ) * ∏ s, (C (c (I s))⁻¹ * toSeries (rowDen gA (I s))) ^ h := by
      rw [hinv]
      simp only [map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [e]
    exact (intSeries v σ).mul_mem hint (Subring.prod_mem _ fun s _ => Subring.pow_mem _
      (hcs (I s)) _)
  obtain ⟨D₁, hD₁0, hD₁i, hD₁e⟩ := exists_norm_poly hP ha hPa hPi
  refine ⟨⟨a⁻¹, inv_ne_zero ha, D₁, hD₁0, hD₁i, hD₁e⟩, MvPolynomial.C Δ0 * D₁,
    ∏ s, Dr (I s) ^ h, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq, map_prod]
    exact Finset.prod_eq_one fun s _ => by rw [map_pow, MvPolynomial.constantCoeff_eq, hDr0,
      one_pow]
  · refine Finset.prod_induction _ (fun x => 0 ≤ gaussVal v x)
      (fun x y hx hy => by rw [AddValuation.map_mul]; exact add_nonneg hx hy)
      (by rw [AddValuation.map_one]) fun s _ => ?_
    rw [AddValuation.map_pow]
    exact nsmul_nonneg (hDri _) _
  · have e1 : ∀ x : K, algebraMap (MvPolynomial σ K) (RegRing σ K) (MvPolynomial.C x) = φ x :=
      fun _ => rfl
    rw [map_prod, map_mul, hD₁e]
    simp only [map_pow, hDre, e1, mul_pow, Finset.prod_mul_distrib]
    have hk : (∏ s, φ (c (I s))⁻¹ ^ h) = φ Δ0 * φ a⁻¹ := by
      rw [← map_mul, hinv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, map_prod]
      simp only [map_pow]
    rw [hk]
    ring

end Factor

end Counting
