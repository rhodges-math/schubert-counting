module

public import SchubertCounting.Paper.CountingPerturbThirdFlagObsRel
public import SchubertCounting.Paper.CountingPerturbThirdFlagZeta
public import SchubertCounting.Paper.CountingThirdFlagFactor

/-! # Observed blocks at the center

At `b = 0` the perturbed target is `g ⊗ I_h`, so the representative of the third flag and its
observations are the scalar ones tensored with `I_h`: the pivot determinants at `b = 0` are
`h`-th powers of the scalar ones (`const_prefixDet_reprH`), and every observed block at `b = 0`
is its scalar observation times `I_h` (`const_obsH`). Hence the hypotheses of `obs_rel_mem` hold
for every observation whose scalar pivot square is invertible, and the quotients `O₁⁻¹ O₂`
reading the parameters of a chart have relative blocks with integral Taylor coefficients
(`obsRatio_rel_mem`): the products and inverses reading the parameters give the result for `ζ`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries
open scoped Kronecker

section Kron

variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α] {h : ℕ}

/-- The flattening of a matrix of scalar blocks is `I_h ⊗ M`; its determinant is `det M ^ h`. -/
theorem det_flatBlk_scalar (M : Matrix α α K) :
    (flatBlk (M.map (Matrix.scalar (Fin h)))).det = M.det ^ h := by
  have e : flatBlk (M.map (Matrix.scalar (Fin h))) =
      (1 : Matrix (Fin h) (Fin h) K) ⊗ₖ M := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [flatBlk, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin]

end Kron

variable {K Γ₀ J : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
  [Fintype J] {v : AddValuation K Γ₀} {n h : ℕ}
  {T : Matrix (Fin n) (Fin n) K}
  {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K)}

/-- The constant-term map on blocks. -/
noncomputable abbrev constBlk (σ K : Type*) [Field K] (h : ℕ) :
    Matrix (Fin h) (Fin h) (MvPowerSeries σ K) →+* Matrix (Fin h) (Fin h) K :=
  (constantCoeff (σ := σ) (R := K)).mapMatrix

omit [Fintype J] in
/-- At `b = 0` the perturbed target is `g ⊗ I_h`. -/
theorem pertTarget_const (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) :
    (pertTarget T (coeBlk Bp)).map (constBlk _ K h) = T.map (Matrix.scalar (Fin h)) := by
  refine Matrix.ext fun r c => ?_
  have hc := coeBlk_const hB0 r c
  ext i l
  have hil := congrFun (congrFun hc i) l
  simp only [Matrix.map_apply] at hil
  simp only [Matrix.map_apply, RingHom.mapMatrix_apply, pertTarget, Matrix.smul_apply,
    smul_eq_mul, map_mul, constantCoeff_C, hil, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype J] in
/-- Scalar blocks at `b = 0`. -/
theorem scalarBlk_const (Xs : Matrix (Fin n) (Fin n) K) :
    (Xs.map (scalarBlk (σ := J × Fin h × Fin h))).map (constBlk _ K h) =
      Xs.map (Matrix.scalar (Fin h)) := by
  refine Matrix.ext fun r c => ?_
  ext i l
  simp only [Matrix.map_apply, RingHom.mapMatrix_apply, scalarBlk, Matrix.smul_apply,
    smul_eq_mul, map_mul, constantCoeff_C, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- The scalar target has the factorization (4.3). -/
theorem exists_factor_scalar (hT : IsMongeTarget v T) : ∃ U τ V, IsFactor T U τ V :=
  exists_thirdFlag_factor T (bottomLeftMinor_ne_zero_pert hT)

/-- **The representative at `b = 0`** is the scalar representative tensored with `I_h`. -/
theorem reprH_const (hT : IsMongeTarget v T) (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (Xs : Matrix (Fin n) (Fin n) K) :
    (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)).map (constBlk _ K h) =
      (reprH T Xs).map (Matrix.scalar (Fin h)) := by
  obtain ⟨UA, τA, VA, hfA⟩ := exists_factor_reg hT hBi hB0
  obtain ⟨U, τ, V, hf⟩ := exists_factor_scalar hT
  have hfS := hfA.map toSeries.mapMatrix
  rw [regTarget_map_toSeries] at hfS
  rw [reprH_map _ hfS, pertTarget_const hB0, scalarBlk_const, reprH_map _ hf]

/-- **Pivot determinants at `b = 0`** are `h`-th powers of the scalar ones. -/
theorem const_prefixDet_reprH (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (Xs : Matrix (Fin n) (Fin n) K)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n) :
    constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I) =
      (prefixSquare (reprH T Xs) ℓ hℓ I).det ^ h := by
  rw [prefixDet, RingHom.map_det, ← det_flatBlk_scalar]
  congr 1
  ext ⟨i, a⟩ ⟨j, b⟩
  have := congrFun (congrFun (congrFun (congrFun (reprH_const hT hBi hB0 Xs) (I a))
    (Fin.castLE hℓ b)) i) j
  simpa [flatBlk, prefixSquare, RingHom.mapMatrix_apply] using this

/-- **Observed blocks at `b = 0`** are the scalar observations times `I_h`. -/
theorem const_obsH (hT : IsMongeTarget v T) (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (Xs : Matrix (Fin n) (Fin n) K)
    (O : ObsData n) (hsq : IsUnit (prefixSquare (reprH T Xs) O.l O.hl O.R)) :
    (obsH O (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)).map constantCoeff =
      obsH O T Xs • (1 : Matrix (Fin h) (Fin h) K) := by
  obtain ⟨UA, τA, VA, hfA⟩ := exists_factor_reg hT hBi hB0
  obtain ⟨U, τ, V, hf⟩ := exists_factor_scalar hT
  have hfS := hfA.map toSeries.mapMatrix
  rw [regTarget_map_toSeries] at hfS
  have hdet : constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk))
      O.hl O.R) ≠ 0 := by
    rw [const_prefixDet_reprH hT hBi hB0 Xs]
    exact pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 hsq).ne_zero
  have hsqS : IsUnit (prefixSquare (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk))
      O.l O.hl O.R) :=
    isUnit_of_det_flatBlk _ ((MvPowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 hdet))
  have e1 := obsH_map (constBlk _ K h) O hfS hsqS
  rw [pertTarget_const hB0, scalarBlk_const] at e1
  have e2 := obsH_map (Matrix.scalar (Fin h)) O hf hsq
  change (constBlk _ K h) _ = _
  rw [e1, ← e2, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- **The bound on the prefix fractions, for quotients of observations**: if all prefix
fractions `f_{ℓ,I}` have integral Taylor coefficients, then for observations `O₁, O₂` with
invertible scalar pivot squares and nonzero scalar values `o₁, o₂`, the relative block of
`O₁(𝓗)⁻¹ O₂(𝓗)` with respect to `o₁⁻¹ o₂` has integral Taylor coefficients. -/
theorem obsRatio_rel_mem [Algebra ℂ K] (hv : ComplexResidue v) [NeZero h]
    (hT : IsMongeTarget v T) (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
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
    (O₁ O₂ : ObsData n) (hsq₁ : IsUnit (prefixSquare (reprH T Xs) O₁.l O₁.hl O₁.R))
    (hsq₂ : IsUnit (prefixSquare (reprH T Xs) O₂.l O₂.hl O₂.R))
    (ho₁ : obsH O₁ T Xs ≠ 0) (ho₂ : obsH O₂ T Xs ≠ 0) (i l : Fin h) :
    C ((obsH O₁ T Xs)⁻¹ * obsH O₂ T Xs)⁻¹ *
      (Ring.inverse (obsH O₁ (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) *
        obsH O₂ (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) i l ∈
      intSeries v (J × Fin h × Fin h) := by
  have hd : ∀ O : ObsData n, IsUnit (prefixSquare (reprH T Xs) O.l O.hl O.R) →
      constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk))
        O.hl O.R) ≠ 0 := fun O hsq => by
    rw [const_prefixDet_reprH hT hBi hB0 Xs]
    exact pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 hsq).ne_zero
  exact ratio_rel_mem ho₁ ho₂
    (obs_rel_mem hv hT hBi hB0 hBc Xs hpre O₁ (hd O₁ hsq₁) ho₁ (const_obsH hT hBi hB0 Xs O₁ hsq₁))
    (obs_rel_mem hv hT hBi hB0 hBc Xs hpre O₂ (hd O₂ hsq₂) ho₂ (const_obsH hT hBi hB0 Xs O₂ hsq₂))
    (const_obsH hT hBi hB0 Xs O₁ hsq₁) i l

end Counting
