module

public import SchubertCounting.Paper.CountingPerturbCyclicLin
public import SchubertCounting.Paper.CountingPerturbMatchingDet
public import Mathlib.Tactic.LinearCombination

/-! # Logarithmic differentiation of unique leading monomials

At the scalar center the reduced derivative of the target change is the exponent matrix of the
rotation values `ρ_{rs}`. This follows by logarithmic differentiation of the unique leading
monomials.

For a scalar square `M` (`h = 1`) perturbed entrywise, `M̃ = blockPert M B`, the block matching
rule says that `det M̃ / det M` reduces to the product of the `B` along the unique least
matching `σ₀` (`det_blockPert`). An entry of the inverse is a ratio of two such determinants, the
cofactor being the determinant of `M' = M` with row `j` replaced by the unit row at `i`. So the
linear coefficient of the relative inverse entry `M̃⁻¹_{ij} / M⁻¹_{ij}` in any variable reduces to
the difference of the linear coefficients of the two products (`linCoeff_inv_rel`): the exponent
of the variable in the least matching of the cofactor minus that in the least matching of `M`.
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries Equiv LinearOrderedAddCommGroupWithTop

variable {K Γ₀ σ ι : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A series reducing to zero has linear coefficients of positive value. -/
theorem linCoeff_pos_of_isPos {f : MvPowerSeries σ K} (hf : IsPosSeries v f) (s : σ) :
    0 < v (linCoeff s f) := hf _

omit [Fintype ι] [DecidableEq ι] in
/-- The linear coefficient of `P₁ / P₂` for series with constant term one. -/
theorem linCoeff_ratio (s : σ) {P₁ P₂ : MvPowerSeries σ K} (h₁ : constantCoeff P₁ = 1)
    (h₂ : constantCoeff P₂ = 1) : linCoeff s (P₁ * P₂⁻¹) = linCoeff s P₁ - linCoeff s P₂ := by
  rw [linCoeff_mul, linCoeff_inv_of_one s h₂, h₁, constantCoeff_inv, h₂, inv_one]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- A ratio of series congruent to `P₁`, `P₂` is congruent to `P₁ / P₂`. -/
theorem isPos_ratio {u₁ u₂ P₁ P₂ : MvPowerSeries σ K} (hu₂ : u₂ ∈ intSeries v σ)
    (hP₁ : P₁ ∈ intSeries v σ) (hP₂ : P₂ ∈ intSeries v σ) (hc₂ : constantCoeff P₂ = 1)
    (h₁ : IsPosSeries v (u₁ - P₁)) (h₂ : IsPosSeries v (u₂ - P₂)) :
    IsPosSeries v (u₁ * u₂⁻¹ - P₁ * P₂⁻¹) := by
  have hv0 : 0 < v (constantCoeff u₂ - 1) := by
    have := h₂ 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_sub, hc₂] at this
  have hu0 : v (constantCoeff u₂) = 0 := by
    have : constantCoeff u₂ = 1 + (constantCoeff u₂ - 1) := by ring
    rw [this, AddValuation.map_add_eq_of_lt_left v (by rw [AddValuation.map_one]; exact hv0),
      AddValuation.map_one]
  have hne : constantCoeff u₂ ≠ 0 := fun e => by
    rw [e, AddValuation.map_zero] at hu0; exact top_ne_zero hu0
  have hP0 : v (constantCoeff P₂) = 0 := by rw [hc₂, AddValuation.map_one]
  have hPne : constantCoeff P₂ ≠ 0 := by rw [hc₂]; exact one_ne_zero
  have hui := inv_mem_intSeries hu₂ hu0
  have hPi := inv_mem_intSeries hP₂ hP0
  have hu := MvPowerSeries.mul_inv_cancel u₂ hne
  have hP := MvPowerSeries.mul_inv_cancel P₂ hPne
  have e : u₁ * u₂⁻¹ - P₁ * P₂⁻¹ =
      (u₁ - P₁) * u₂⁻¹ + P₁ * (u₂⁻¹ * (P₂ - u₂) * P₂⁻¹) := by
    linear_combination (P₁ * P₂⁻¹) * hu - (P₁ * u₂⁻¹) * hP
  rw [e]
  refine (h₁.mul_right hui).add ?_
  refine IsPosSeries.mul_left ?_ hP₁
  have h3 : IsPosSeries v (P₂ - u₂) := by
    have := h₂.neg; rwa [neg_sub] at this
  exact (h3.mul_left hui).mul_right hPi

omit [Fintype ι] in
/-- The cofactor of a perturbed scalar square is the perturbed square of the row-replaced
matrix. -/
theorem updateRow_blockPert (M : Matrix ι ι K)
    (B : ι → ι → Matrix (Fin 1) (Fin 1) (MvPowerSeries σ K)) (i j : ι) :
    (blockPert M B).updateRow (0, j) (Pi.single (0, i) 1) =
      blockPert (M.updateRow j (Pi.single i 1)) (fun x y => if x = j then 1 else B x y) := by
  funext p q
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have hp1 : p1 = 0 := Subsingleton.elim _ _
  have hq1 : q1 = 0 := Subsingleton.elim _ _
  subst hp1 hq1
  by_cases hp : p2 = j
  · subst hp
    simp only [Matrix.updateRow_self, blockPert, ↓reduceIte, Matrix.one_apply_eq, mul_one]
    by_cases hq : q2 = i
    · subst hq; simp
    · rw [Pi.single_eq_of_ne (by simp [hq]), Pi.single_eq_of_ne hq, map_zero]
  · rw [Matrix.updateRow_ne (by simp [hp]), blockPert, blockPert, Matrix.updateRow_ne hp]
    simp [hp]

omit [Fintype ι] [DecidableEq ι] in
/-- The determinants of the `1 × 1` blocks along a matching have constant term one. -/
theorem constantCoeff_prod_det {B : ι → ι → Matrix (Fin 1) (Fin 1) (MvPowerSeries σ K)}
    (hB0 : ∀ i j, (B i j).map constantCoeff = 1) (π : Perm ι) (z : ι) :
    constantCoeff (B (π z) z).det = 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hB0, Matrix.det_one]

/-- **Logarithmic differentiation of the leading monomials** (`h = 1`). If `M` and the
cofactor matrix `M' = M` with row `j` replaced by the unit row at `i` have unique least matchings
`σ₀`, `ρ₀`, then the linear coefficient in `s` of the relative inverse entry
`M̃⁻¹_{ij} / M⁻¹_{ij}` reduces to `∑_z [s] B'_{ρ₀ z, z} - ∑_z [s] B_{σ₀ z, z}`, where `B'` is
`B` with the row `j` replaced by `1`. -/
theorem linCoeff_inv_rel {M : Matrix ι ι K} {σ₀ ρ₀ : Perm ι} (hM : IsUniqueLeast v M σ₀)
    {i j : ι} (hM' : IsUniqueLeast v (M.updateRow j (Pi.single i 1)) ρ₀)
    {B : ι → ι → Matrix (Fin 1) (Fin 1) (MvPowerSeries σ K)}
    (hB : ∀ x y a b, B x y a b ∈ intSeries v σ) (hB0 : ∀ x y, (B x y).map constantCoeff = 1)
    (s : σ) :
    0 < v (linCoeff s (C (M⁻¹ i j)⁻¹ * (blockPert M B)⁻¹ (0, i) (0, j)) -
      (∑ z, linCoeff s ((if ρ₀ z = j then 1 else B (ρ₀ z) z) 0 0) -
        ∑ z, linCoeff s (B (σ₀ z) z 0 0))) := by
  set M' := M.updateRow j (Pi.single i 1)
  set B' : ι → ι → Matrix (Fin 1) (Fin 1) (MvPowerSeries σ K) :=
    fun x y => if x = j then 1 else B x y
  have hB' : ∀ x y a b, B' x y a b ∈ intSeries v σ := fun x y a b => by
    simp only [B']
    split_ifs
    · rw [Matrix.one_apply]; split_ifs
      exacts [Subring.one_mem _, Subring.zero_mem _]
    · exact hB x y a b
  have hB'0 : ∀ x y, (B' x y).map constantCoeff = 1 := fun x y => by
    simp only [B']
    split_ifs
    · exact Matrix.map_one _ (map_zero _) (map_one _)
    · exact hB0 x y
  obtain ⟨hu₁, hp₁⟩ := det_blockPert hM' hB'
  obtain ⟨hu₂, hp₂⟩ := det_blockPert hM hB
  have hD := det_ne_zero_of_unique hM
  have hD' := det_ne_zero_of_unique hM'
  set u₁ := C ((M'.det ^ 1)⁻¹) * (blockPert M' B').det
  set u₂ := C ((M.det ^ 1)⁻¹) * (blockPert M B).det
  set P₁ := ∏ z, (B' (ρ₀ z) z).det
  set P₂ := ∏ z, (B (σ₀ z) z).det
  have hc₁ : constantCoeff P₁ = 1 := by
    rw [map_prod]; exact prod_eq_one fun z _ => constantCoeff_prod_det hB'0 ρ₀ z
  have hc₂ : constantCoeff P₂ = 1 := by
    rw [map_prod]; exact prod_eq_one fun z _ => constantCoeff_prod_det hB0 σ₀ z
  have hdetB : ∀ (B : ι → ι → Matrix (Fin 1) (Fin 1) (MvPowerSeries σ K)) x y,
      (B x y).det = B x y 0 0 := fun B x y => Matrix.det_unique _
  have hP₂ : P₂ ∈ intSeries v σ := Subring.prod_mem _ fun z _ => by
    rw [hdetB]; exact hB _ _ _ _
  have hP₁ : P₁ ∈ intSeries v σ := Subring.prod_mem _ fun z _ => by
    rw [hdetB]; exact hB' _ _ _ _
  have hpos := isPos_ratio hu₂ hP₁ hP₂ hc₂ hp₁ hp₂
  -- the relative inverse entry is `u₁ / u₂`
  obtain ⟨w, -, hdw⟩ := exists_det_blockPert hM hB hB0
  have hunit : IsUnit (blockPert M B).det := IsUnit.of_mul_eq_one _ hdw
  have hc0 : constantCoeff u₂ ≠ 0 := by
    have := hp₂ 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, hc₂] at this
    intro e; rw [e, zero_sub, AddValuation.map_neg, AddValuation.map_one] at this
    exact lt_irrefl _ this
  have hrel : C (M⁻¹ i j)⁻¹ * (blockPert M B)⁻¹ (0, i) (0, j) = u₁ * u₂⁻¹ := by
    have hX : C (M⁻¹ i j)⁻¹ * (blockPert M B)⁻¹ (0, i) (0, j) * u₂ = u₁ := by
      have hMij : M⁻¹ i j = M.det⁻¹ * M'.det := by
        rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
          smul_eq_mul]
      have hNij : (blockPert M B)⁻¹ (0, i) (0, j) =
          Ring.inverse (blockPert M B).det * (blockPert M' B').det := by
        rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, updateRow_blockPert,
          smul_eq_mul]
      rw [hNij, hMij]
      simp only [u₁, u₂, pow_one]
      have e1 : Ring.inverse (blockPert M B).det * (blockPert M B).det = 1 :=
        Ring.inverse_mul_cancel _ hunit
      have e2 : (M.det⁻¹ * M'.det)⁻¹ * M.det⁻¹ = M'.det⁻¹ := by
        field_simp
      calc C (M.det⁻¹ * M'.det)⁻¹ * (Ring.inverse (blockPert M B).det *
            (blockPert M' B').det) * (C M.det⁻¹ * (blockPert M B).det) =
          C ((M.det⁻¹ * M'.det)⁻¹ * M.det⁻¹) *
            (Ring.inverse (blockPert M B).det * (blockPert M B).det) *
              (blockPert M' B').det := by rw [map_mul]; ring
        _ = C M'.det⁻¹ * (blockPert M' B').det := by rw [e1, e2, mul_one]
    rw [← hX, mul_assoc, MvPowerSeries.mul_inv_cancel _ hc0, mul_one]
  have hlc := linCoeff_pos_of_isPos hpos s
  rw [linCoeff_sub, linCoeff_ratio s hc₁ hc₂, ← hrel] at hlc
  have e1 : linCoeff s P₁ = ∑ z, linCoeff s (B' (ρ₀ z) z 0 0) := by
    rw [linCoeff_prod s _ _ fun z _ => constantCoeff_prod_det hB'0 ρ₀ z]
    simp only [hdetB]
  have e2 : linCoeff s P₂ = ∑ z, linCoeff s (B (σ₀ z) z 0 0) := by
    rw [linCoeff_prod s _ _ fun z _ => constantCoeff_prod_det hB0 σ₀ z]
    simp only [hdetB]
  rw [e1, e2] at hlc
  exact hlc

end Counting
