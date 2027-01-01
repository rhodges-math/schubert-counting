module

public import SchubertCounting.Paper.CountingPerturbThirdFlagPrefix
public import SchubertCounting.Paper.CountingPerturbFactor
public import SchubertCounting.Paper.CountingPerturbTaylor

/-! # The presentation of the prefix fractions

Let `g` be a lower target with strictly Monge values, and perturb it by polynomial blocks `B`
with integral coefficients and constant term `I_h` (`pertTarget`, entries `g_{rc} B_{rc}`). Over
power series the perturbed target factors as `U P_{w₀} τ V` (`exists_factor_pertTarget`). Let
`W = U⁻¹` and `𝓗 = W X` for a scalar matrix `X` repeated in blocks
(`𝓗(b) = U(g(b))⁻¹ (X P_{w₀w} ⊗ I_h)`). For `ℓ` block rows `I` with nonzero prefix determinant at
`0`, the prefix fraction `f_{ℓ,I} = det 𝓗_{I,[ℓ]} / det 𝓗(0)_{I,[ℓ]}` satisfies
`f_{ℓ,I} · D = N` for polynomials `N`, `D` with constant term `1`, `D` integral
(`exists_prefix_presentation`): each `f_{ℓ,I}` has a presentation `N_{ℓ,I}/D_{ℓ,I}` by
polynomials with constant term one in which `D_{ℓ,I}` is integral, since the adjugate formula
gives denominators that are products of corner determinants, which we normalize by their constant
terms. The normalized corner determinants are integral of constant term `1`
(`normCorner_mem`), by the block matching rule.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] [Fintype σ]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- The polynomials inside the power series. -/
noncomputable abbrev polySub (σ K : Type*) [Field K] : Subring (MvPowerSeries σ K) :=
  (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := K)).range

omit [Fintype σ] in
/-- Polynomials lie in the subring of polynomials inside the power series. -/
theorem coe_mem_polySub (p : MvPolynomial σ K) : (p : MvPowerSeries σ K) ∈ polySub σ K :=
  ⟨p, rfl⟩

/-- The scalar block `x I_h`. -/
noncomputable def scalarBlk (x : K) : Matrix (Fin h) (Fin h) (MvPowerSeries σ K) :=
  (C x : MvPowerSeries σ K) • 1

variable {T : Matrix (Fin n) (Fin n) K}
  {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial σ K)}

/-- The perturbation blocks as power series. -/
def coeBlk (Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial σ K)) :
    Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K) :=
  fun r c => (Bp r c).map (fun p => (p : MvPowerSeries σ K))

/-- Gauss integral polynomial blocks are integral series. -/
theorem coeBlk_int (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b)) (r c : Fin n) (a b : Fin h) :
    coeBlk Bp r c a b ∈ intSeries v σ :=
  (coe_mem_intSeries_iff _).2 (hBi r c a b)

omit [Fintype σ] in
/-- Polynomial blocks of constant term `I_h` have constant term `I_h` as series. -/
theorem coeBlk_const (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (r c : Fin n) :
    (coeBlk Bp r c).map constantCoeff = 1 := by
  ext a b
  have := congrFun (congrFun (hB0 r c) a) b
  simp only [Matrix.map_apply] at this
  simp only [coeBlk, Matrix.map_apply, constCoeff_coe_poly, this]

omit [Fintype σ] in
/-- The entries of the perturbed target are polynomials. -/
theorem pertTarget_mem_polySub (r c : Fin n) (a b : Fin h) :
    pertTarget T (coeBlk Bp) r c a b ∈ polySub σ K := by
  simp only [pertTarget, Matrix.smul_apply, smul_eq_mul, coeBlk, Matrix.map_apply]
  rw [← MvPolynomial.coe_C]
  exact (polySub σ K).mul_mem (coe_mem_polySub _) (coe_mem_polySub _)

/-- **Normalized corner determinants**: the corner determinant `d_k` of the perturbed
target has a nonzero constant term `c`, and `d_k / c` is integral. -/
theorem normCorner_mem (hT : IsMongeTarget v T) (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (k : ℕ) (hk : k ≤ n) :
    constantCoeff (cornerDet (pertTarget T (coeBlk Bp)) k hk) ≠ 0 ∧
      C (constantCoeff (cornerDet (pertTarget T (coeBlk Bp)) k hk))⁻¹ *
        cornerDet (pertTarget T (coeBlk Bp)) k hk ∈ intSeries v σ := by
  obtain ⟨σ₀, hint, hpos⟩ := det_corner_pert hT (coeBlk_int hBi) k hk
  set d := cornerDet (pertTarget T (coeBlk Bp)) k hk
  set m := bottomLeftMinor T k hk
  have hm : m ≠ 0 := bottomLeftMinor_ne_zero_pert hT k hk
  have hprod : constantCoeff (∏ c, (coeBlk Bp (botRows k hk (σ₀ c)) (leftCols k hk c)).det) =
      1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun c _ => ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, coeBlk_const hB0, Matrix.det_one]
  set e := constantCoeff (C ((m ^ h)⁻¹) * d)
  have he1 : 0 < v (e - 1) := by
    have := hpos 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hprod] at this
    exact this
  have hev : v e = 0 := by
    have : e = (e - 1) + 1 := by ring
    rw [this, AddValuation.map_add_eq_of_lt_right v (by rwa [AddValuation.map_one]),
      AddValuation.map_one]
  have he0 : e ≠ 0 := fun h0 => by
    rw [h0, AddValuation.map_zero] at hev
    exact LinearOrderedAddCommGroupWithTop.top_ne_zero hev
  have hed : e = (m ^ h)⁻¹ * constantCoeff d := by
    simp only [e, map_mul, constantCoeff_C]
  have hc : constantCoeff d ≠ 0 := fun h0 => he0 (by rw [hed, h0, mul_zero])
  refine ⟨hc, ?_⟩
  have hinv : (constantCoeff d)⁻¹ = e⁻¹ * (m ^ h)⁻¹ := by
    rw [hed, mul_inv, inv_inv, mul_comm (m ^ h), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm),
      mul_one]
  rw [hinv, map_mul, mul_assoc]
  refine (intSeries v σ).mul_mem (C_mem_intSeries ?_) hint
  rw [AddValuation.map_inv, hev, neg_zero]

omit [Fintype σ] in
/-- The entries of scalar blocks are polynomials. -/
theorem scalarBlk_mem_polySub (x : K) (a b : Fin h) :
    (scalarBlk x : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) a b ∈ polySub σ K := by
  simp only [scalarBlk, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [← MvPolynomial.coe_C]
  refine (polySub σ K).mul_mem (coe_mem_polySub _) ?_
  split_ifs
  · exact (polySub σ K).one_mem
  · exact (polySub σ K).zero_mem

/-- The prefix determinant `det 𝓗_{I,[ℓ]}` of a block matrix, flattened. -/
noncomputable def prefixDet {R : Type*} [CommRing R]
    (H : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) {ℓ : ℕ} (hℓ : ℓ ≤ n)
    (I : Fin ℓ → Fin n) : R :=
  (flatBlk (H.submatrix I (Fin.castLE hℓ))).det

/-- **The presentation of the prefix fractions.** For the representative `𝓗 = U⁻¹ (X ⊗ I_h)` of
the third flag along the perturbed target and `ℓ` block rows `I` whose prefix determinant `Δ` has
nonzero constant term, `(Δ / Δ(0)) · D = N` for polynomials `N`, `D` with constant term `1`, `D`
integral (a product of normalized corner determinants). -/
theorem exists_prefix_presentation (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
    {U τ V W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))}
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hg : pertTarget T (coeBlk Bp) = U * permBlock Fin.revPerm * τ * V)
    (hW : IsUpperUni W) (hWU : W * U = 1) (Xs : Matrix (Fin n) (Fin n) K) {ℓ : ℕ}
    (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n)
    (h0 : constantCoeff (prefixDet (W * Xs.map scalarBlk) hℓ I) ≠ 0) :
    ∃ N D : MvPolynomial σ K, N.coeff 0 = 1 ∧ D.coeff 0 = 1 ∧ 0 ≤ gaussVal v D ∧
      C (constantCoeff (prefixDet (W * Xs.map scalarBlk) hℓ I))⁻¹ *
        prefixDet (W * Xs.map scalarBlk) hℓ I * (D : MvPowerSeries σ K) =
        (N : MvPowerSeries σ K) := by
  set g := pertTarget T (coeBlk Bp)
  set Δ := prefixDet (W * Xs.map scalarBlk) hℓ I
  have hd : ∀ k (hk : k ≤ n), IsUnit (cornerDet g k hk) := fun k hk =>
    isUnit_det_corner_pert hT (coeBlk_int hBi) (coeBlk_const hB0) k hk
  have hgS : ∀ r c a b, g r c a b ∈ polySub σ K := pertTarget_mem_polySub
  have hX : ∀ r c (a b : Fin h), Xs.map (scalarBlk (h := h) (σ := σ)) r c a b ∈ polySub σ K :=
    fun r c a b => scalarBlk_mem_polySub _ a b
  obtain ⟨N₀, hN₀⟩ := det_prefix_mul_mem (polySub σ K) hτ hV hg hW hWU hgS hd _ hX hℓ I
  have hrow : ∀ i, rowDen g i ∈ polySub σ K := fun i =>
    det_mem_subring _ _ fun x y => hgS _ _ _ _
  choose p hp using hrow
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hp hN₀
  set c : Fin n → K := fun i => constantCoeff (rowDen g i)
  have hc : ∀ i, c i ≠ 0 ∧ C (c i)⁻¹ * rowDen g i ∈ intSeries v σ := fun i =>
    normCorner_mem hT hBi hB0 _ _
  set D : MvPolynomial σ K := ∏ s, (MvPolynomial.C (c (I s))⁻¹ * p (I s)) ^ h
  have hDc : (D : MvPowerSeries σ K) = ∏ s, (C (c (I s))⁻¹ * rowDen g (I s)) ^ h := by
    simp only [D, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_pow, map_mul]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, hp]
  have hD0 : D.coeff 0 = 1 := by
    rw [← constCoeff_coe_poly, hDc, map_prod]
    refine Finset.prod_eq_one fun s _ => ?_
    rw [map_pow, map_mul, constantCoeff_C, inv_mul_cancel₀ (hc (I s)).1, one_pow]
  have hDi : 0 ≤ gaussVal v D := by
    rw [← coe_mem_intSeries_iff, hDc]
    exact Subring.prod_mem _ fun s _ => Subring.pow_mem _ (hc (I s)).2 _
  set κ : K := (constantCoeff Δ)⁻¹ * ∏ s, ((c (I s))⁻¹) ^ h
  have hkey : C (constantCoeff Δ)⁻¹ * Δ * (D : MvPowerSeries σ K) =
      ((MvPolynomial.C κ * N₀ : MvPolynomial σ K) : MvPowerSeries σ K) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, hN₀, hDc]
    simp only [mul_pow, Finset.prod_mul_distrib, κ, map_mul, map_prod, map_pow, Δ, prefixDet]
    ring
  refine ⟨MvPolynomial.C κ * N₀, D, ?_, hD0, hDi, hkey⟩
  rw [← constCoeff_coe_poly, ← hkey, map_mul, map_mul, constantCoeff_C, inv_mul_cancel₀ h0,
    one_mul, constCoeff_coe_poly, hD0]

end Counting
