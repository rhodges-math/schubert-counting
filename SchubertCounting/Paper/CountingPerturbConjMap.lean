module

public import SchubertCounting.Paper.CountingPerturbConjRel
public import SchubertCounting.Paper.CountingPerturbCompareComp
public import SchubertCounting.Paper.CountingThirdFlag

/-! # Rotated charts under substitutions and diagonal multipliers

Tools for the diagonal action (a block diagonal with entries `L_i` sends a chart parameter `q`
at `(p, c)` to `L_c q L_p⁻¹`) on a common flag `D P_π X(q B) P_{z₁}`:
* `rotRep_map`: a `K`-algebra map of series acts on the relative parameters `B`;
* `dpMap_mul_diagonal`: `D P_π diag(L) = diag(L ∘ π⁻¹) D P_π` (reversal conjugates the diagonal
  group by `P_{w₀}`);
* `relVar_map_eq`: substituting the relative diagonal action (resp. the inclusion of the chart
  variables) into the relative chart parameters `I_h + ξ_j`.
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {n h : ℕ}

section Map

variable {σ τ : Type*}

/-- **A substitution acts on the relative parameters of a rotated chart.** -/
theorem rotRep_map (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K) (d : Fin n → K)
    (π a z : Equiv.Perm (Fin n)) (q : ℕ → K)
    (B : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :
    (rotRep d π a z q B).map (φ : MvPowerSeries σ K →+* MvPowerSeries τ K).mapMatrix =
      rotRep d π a z q fun j => (B j).map φ := by
  rw [rotRep_eq_map, rotRep_eq_map, Matrix.map_mul, Matrix.map_map, chartMatrix_map_hom]
  congr 1
  · refine Matrix.ext fun r c => ?_
    simp only [Function.comp_apply, Matrix.map_apply]
    exact mapMatrix_algebraMap φ _
  · congr 1
    funext j
    refine Matrix.ext fun i l => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.coe_coe, map_mul]
    rw [show φ (C (q j)) = C (q j) from φ.commutes (q j)]

/-- **`D P_π diag(L) = diag(L ∘ π⁻¹) D P_π`** for a scalar diagonal `D`. -/
theorem dpMap_mul_diagonal (d : Fin n → K) (π : Equiv.Perm (Fin n))
    (L : Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :
    (diagonal d * permBlock π).map (algebraMap K (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))) *
        diagonal L =
      diagonal (fun r => L (π.symm r)) *
        (diagonal d * permBlock π).map (algebraMap K _) := by
  have e1 : (permBlock π : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))) *
      diagonal L = diagonal (fun r => L (π.symm r)) * permBlock π := by
    rw [diagonal_mul_permBlock]
    simp
  have e2 : diagonal (fun r => algebraMap K (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) (d r)) *
      diagonal (fun r => L (π.symm r)) =
        diagonal (fun r => L (π.symm r)) * diagonal (fun r => algebraMap K _ (d r)) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext r
    exact Algebra.commutes _ _
  rw [Matrix.map_mul, permBlock_map_hom, diagonal_map (map_zero _), Matrix.mul_assoc, e1,
    ← Matrix.mul_assoc, e2, Matrix.mul_assoc]

end Map

/-- A diagonal matrix of units lies in `B⁺`. -/
theorem inUpperBorel_diagonal_units {Q : Type*} [Ring Q] {L : Fin n → Q} (hL : ∀ r, IsUnit (L r)) :
    InUpperBorel (diagonal L) :=
  IsDiagUnit.inUpperBorel ⟨fun r c h => diagonal_apply_ne _ h, fun k => by
    rw [diagonal_apply_eq]; exact hL k⟩

variable {a z : Equiv.Perm (Fin n)}

/-- The chart variables inside the variables of the relative diagonal action. -/
noncomputable def chartIncl (a z : Equiv.Perm (Fin n)) (h : ℕ) :
    Fin (paramCount a z) × Fin h × Fin h → MvPowerSeries (diagVars a z h) K :=
  fun p => X (Sum.inl p)

/-- The inclusion of the chart variables is a substitution. -/
theorem hasSubst_chartIncl : HasSubst (chartIncl (K := K) a z h) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _

/-- The relative diagonal action is a substitution. -/
theorem hasSubst_diagRel : HasSubst (diagRel (K := K) a z h) :=
  hasSubst_of_constantCoeff_zero constantCoeff_diagRel

/-- A `K`-algebra map of series fixes the identity block. -/
theorem algHom_one_apply {σ τ : Type*} (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (i l : Fin h) : φ ((1 : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) i l) =
      (1 : Matrix (Fin h) (Fin h) (MvPowerSeries τ K)) i l := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  exacts [map_one _, map_zero _]

/-- Substituting `ξ ↦ ξ` into `I_h + ξ_j` gives the relative chart parameter `Ξ_j`. -/
theorem relVar_map_chartIncl (j : ℕ) :
    (relVar (K := K) (paramCount a z) h j).map
      (substAlgHom (R := K) (hasSubst_chartIncl (K := K) (a := a) (z := z) (h := h))) =
      chartBlk (K := K) _ h j := by
  refine Matrix.ext fun i l => ?_
  rw [Matrix.map_apply, relVar, chartBlk, Matrix.add_apply, Matrix.add_apply, map_add,
    algHom_one_apply, Matrix.of_apply, Matrix.of_apply]
  split_ifs
  · rw [coe_substAlgHom, subst_X hasSubst_chartIncl, chartIncl]
  · rw [map_zero]

/-- Substituting the relative diagonal action into `I_h + ξ_j` gives `Λ_c Ξ_j Λ_p⁻¹`. -/
theorem relVar_map_diagRel (j : ℕ) :
    (relVar (K := K) (paramCount a z) h j).map
      (substAlgHom (R := K) (hasSubst_diagRel (K := K) (a := a) (z := z) (h := h))) =
      diagRelBlk (K := K) a z h j := by
  refine Matrix.ext fun i l => ?_
  rw [Matrix.map_apply, relVar, Matrix.add_apply, map_add, algHom_one_apply, Matrix.of_apply]
  split_ifs with hj
  · rw [coe_substAlgHom, subst_X hasSubst_diagRel, diagRel, Matrix.sub_apply, add_sub_cancel]
  · rw [map_zero, add_zero, diagRelBlk, dite_eq_right hj, chartBlk, Matrix.add_apply,
      Matrix.of_apply, dite_eq_right hj, add_zero]

end Counting
