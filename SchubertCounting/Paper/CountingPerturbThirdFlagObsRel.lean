module

public import SchubertCounting.Paper.CountingPerturbThirdFlagLemma

/-! # The bound on the prefix fractions for observed blocks: Taylor coefficients

By the adjugate formula the entries of an observed block have polynomial denominators that are
products of normalized corner determinants and prefix numerators, with scalar factors absorbed
into the numerators. The denominators are integral with constant term one. Clearing them shows
that the entry numerators are integral, so the Taylor coefficients are integral as well. The
presentation is `exists_obs_presentation`; the Gauss integrality is `gaussValFrac_obsF_nonneg`;
together they give `obs_rel_mem`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {K Γ₀ J : Type*} [Field K] [Algebra ℂ K] [LinearOrderedAddCommGroupWithTop Γ₀]
  [Fintype J] {v : AddValuation K Γ₀} {n h : ℕ}
  {T : Matrix (Fin n) (Fin n) K}
  {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K)}

omit [Algebra ℂ K] in
/-- **Denominators of an observed block over `RegRing`**: each entry has a presentation
`x · D = N` with `D` a product of a normalized corner determinant and a normalized prefix
determinant, integral of constant term `1`. -/
theorem exists_obs_presentation (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (Xs : Matrix (Fin n) (Fin n) K)
    (O : ObsData n)
    (hsq : constantCoeff
      (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) O.hl O.R) ≠ 0)
    (hint : C (constantCoeff
      (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) O.hl O.R))⁻¹ *
        prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) O.hl O.R ∈
          intSeries v (J × Fin h × Fin h))
    (i l : Fin h) :
    ∃ N D : MvPolynomial (J × Fin h × Fin h) K, D.coeff 0 = 1 ∧ 0 ≤ gaussVal v D ∧
      obsH O (regTarget T Bp) (regScalar Xs) i l *
        algebraMap _ (RegRing (J × Fin h × Fin h) K) D = algebraMap _ _ N := by
  obtain ⟨UA, τA, VA, hfA⟩ := exists_factor_reg hT hBi hB0
  set HA := reprH (regTarget T Bp) (regScalar (h := h) (σ := J × Fin h × Fin h) Xs)
  obtain ⟨hsqA, -⟩ := isUnit_prefixSquare_reg hT hBi hB0 Xs O.hl O.R hsq
  obtain ⟨hWu, hWl, -⟩ := hfA.1.ringInverse
  have hHA : HA = Ring.inverse UA * regScalar Xs := reprH_eq hfA _
  have hmem := obs_mul_mem (polyReg _ K) hfA.2.1 hfA.2.2.1 hfA.2.2.2 hWu hWl regTarget_mem
    (isUnit_cornerDet_reg hT hBi hB0) (regScalar Xs) (regScalar_mem Xs) O
    (by rw [← hHA]; exact hsqA) i l
  rw [← hHA] at hmem
  obtain ⟨Nm, hNm⟩ := hmem
  have hpd := toSeries_prefixDet_reg hT hBi hB0 Xs O.hl O.R
  obtain ⟨⟨κ, -, D₁, hD₁0, hD₁i, hD₁e⟩, -⟩ := exists_prefix_norm hT hBi hB0 hfA Xs O.hl O.R
    (by rw [hpd]; exact hsq) (by rw [hpd]; exact hint)
  obtain ⟨Dr, -, hDr0, hDri, hDre⟩ := exists_rowDen_norm hT hBi hB0 O.row
  set φ : K →+* RegRing (J × Fin h × Fin h) K :=
    (algebraMap (MvPolynomial (J × Fin h × Fin h) K) (RegRing (J × Fin h × Fin h) K)).comp
      MvPolynomial.C
  set cr := constantCoeff (toSeries (rowDen (regTarget T Bp) O.row))
  set P := prefixDet HA O.hl O.R * ∏ s, rowDen (regTarget T Bp) (O.R s) ^ h
  have hNm' : algebraMap _ (RegRing (J × Fin h × Fin h) K) Nm =
      rowDen (regTarget T Bp) O.row * P * obsH O (regTarget T Bp) (regScalar Xs) i l := hNm
  have hD₁e' : algebraMap _ (RegRing (J × Fin h × Fin h) K) D₁ = φ κ * P := hD₁e
  have hDre' : algebraMap _ (RegRing (J × Fin h × Fin h) K) Dr =
      φ cr⁻¹ * rowDen (regTarget T Bp) O.row := hDre
  refine ⟨MvPolynomial.C (cr⁻¹ * κ) * Nm, Dr * D₁, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq, hDr0, hD₁0, one_mul]
  · rw [AddValuation.map_mul]
    exact add_nonneg hDri hD₁i
  · rw [map_mul, map_mul, hDre', hD₁e', hNm']
    change _ = φ (cr⁻¹ * κ) * _
    rw [map_mul]
    ring

/-- **The bound on the prefix fractions for observed blocks**: if all prefix fractions
`f_{ℓ,I}` have integral Taylor coefficients, then every observed block `O(𝓗)` whose pivot square
is invertible at `b = 0` and whose value at `b = 0` is `o I_h`, `o ≠ 0`, has `o⁻¹ O(𝓗)` with
integral Taylor coefficients. -/
theorem obs_rel_mem (hv : ComplexResidue v) [NeZero h] (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
    (hBc : ∀ (u : (Matrix (Fin h) (Fin h) K)ˣ) r c, (Bp r c).map (conjPoly u) =
      (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * Bp r c *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C)
    (Xs : Matrix (Fin n) (Fin n) K)
    (hpre : ∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
      constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I) ≠ 0 →
      C (constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I))⁻¹ *
        prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I ∈
          intSeries v (J × Fin h × Fin h))
    (O : ObsData n)
    (hsq : constantCoeff
      (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) O.hl O.R) ≠ 0)
    {o : K} (ho : o ≠ 0)
    (hobs0 : (obsH O (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)).map constantCoeff = o • 1)
    (i l : Fin h) :
    C o⁻¹ * obsH O (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk) i l ∈
      intSeries v (J × Fin h × Fin h) := by
  obtain ⟨N, D, hD0, hDi, hx⟩ :=
    exists_obs_presentation hT hBi hB0 Xs O hsq (hpre O.l O.hl O.R hsq) i l
  obtain ⟨UA, τA, VA, hfA⟩ := exists_factor_reg hT hBi hB0
  obtain ⟨-, hsqU⟩ := isUnit_prefixSquare_reg hT hBi hB0 Xs O.hl O.R hsq
  set x := obsH O (regTarget T Bp) (regScalar Xs) i l
  set c := algebraMap (MvPolynomial (J × Fin h × Fin h) K) (RegRing (J × Fin h × Fin h) K)
    (MvPolynomial.C o⁻¹)
  have hx' : (c * x) * algebraMap _ (RegRing (J × Fin h × Fin h) K) D =
      algebraMap _ _ (MvPolynomial.C o⁻¹ * N) := by
    rw [mul_assoc, hx, map_mul]
  have hS : toSeries (c * x) =
      C o⁻¹ * obsH O (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk) i l := by
    have := obsH_map toSeries.mapMatrix O hfA hsqU
    rw [regTarget_map_toSeries, regScalar_map_toSeries] at this
    rw [map_mul, toSeries_algebraMap, MvPolynomial.coe_C, ← this]
    rfl
  have hF : toFrac (c * x) =
      (algebraMap K (FractionRing (MvPolynomial (J × Fin h × Fin h) K)) o⁻¹ •
        obsH O (ratTarget T Bp) (Xs.map (scalarBlkF (J := J)))) i l := by
    have := obsH_map toFrac.mapMatrix O hfA hsqU
    rw [regTarget_map_toFrac, regScalar_map_toFrac] at this
    rw [Matrix.smul_apply, smul_eq_mul, ← this, map_mul, toFrac_algebraMap,
      IsScalarTower.algebraMap_apply K (MvPolynomial (J × Fin h × Fin h) K),
      MvPolynomial.algebraMap_eq]
    rfl
  rw [← hS, toSeries_mem_iff_gaussValFrac hDi hD0 hx', hF]
  exact gaussValFrac_obsF_nonneg hv hT hBi hB0 hBc Xs hpre O hsq ho hobs0 i l

end Counting
