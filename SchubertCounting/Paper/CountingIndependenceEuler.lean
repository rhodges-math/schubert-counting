module

public import SchubertCounting.Paper.CountingIndependenceMap
public import SchubertCounting.Paper.CountingIndependenceSpan
public import SchubertCounting.Paper.CountingIndependenceValues
public import SchubertCounting.Paper.CountingFormulaSetup
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The Euler derivations at a valued target

Let `p` be a point of the three charts with blocks of size `1` over `𝔽 = IterPuiseux m` (any
number `m` of variables) whose target is a valued target `g` (values `ω ∈ ℚ^m`, independent over
`ℚ`). For each of the `m` Euler derivations `∂_i = s_i ∂/∂s_i` the homomorphism
`f ↦ f + ε ∂_i f` gives a tangent point (`isTangentAt_dual`) with target variation `∂_i g`
(`eulerTarget`) and right logarithmic variations `(∂_i Q) / Q` of the list `Q` (`eulerVar`).

The relative input variations `L_{e i} = (∂_i g_e) / g_e` form an integral matrix whose reduction
has rows `ν g_e = ω_e` (`residue_euler_div`); these `N` rows are independent, so `L` has an
integral right inverse `L⁻¹` (`exists_integral_rightInv`; for `m = N` it is the inverse). Hence
the variations `∂_i g` span the lower matrices: the coordinate variation `g_e E_e` is
`∑_i (L⁻¹)_{i e} ∂_i g` (`single_eq_sum_eulerTarget`). With the tangent isomorphisms at the local
solutions this defines the differential `D`, and uniqueness of the tangent lift gives
`D (g_e E_e) = ∑_i (L⁻¹)_{i e} (∂_i Q) / Q`, i.e. `L_Q = D L_g` (`exists_isDiff_euler`).
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux Matrix

variable {n m : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- A `1 × 1` matrix is determined by its entry. -/
theorem blk1_ext {α : Type*} {M N : Matrix (Fin 1) (Fin 1) α} (h : M 0 0 = N 0 0) : M = N := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h

/-- The entry of a scalar `1 × 1` matrix. -/
@[simp] theorem scalar_fin_one_apply {α : Type*} [Semiring α] (t : α) (i j : Fin 1) :
    (Matrix.scalar (Fin 1) t) i j = t := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

/-- The homomorphism `f ↦ f + ε ∂_i f` of the `i`-th Euler derivation. -/
noncomputable def eulerHom (m : ℕ) (i : Fin m) :
    IterPuiseux m →+* DualNumber (IterPuiseux m) :=
  (eulerDual m i).toRingHom

/-- The target variation `∂_i g` of the `i`-th Euler derivation. -/
noncomputable def eulerTarget (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (i : Fin m) :
    Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m)) :=
  epsMat (p.T.map (eulerHom m i).mapMatrix)

/-- The right logarithmic variations `(∂_i Q) Q⁻¹` of the list `Q`. -/
noncomputable def eulerVar (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (i : Fin m) (j : Fin (outLen n a a' z)) :
    Matrix (Fin 1) (Fin 1) (IterPuiseux m) :=
  epsBlk ((eulerHom m i).mapMatrix (p.outBlocks j)) * Ring.inverse (p.outBlocks j)

/-- **The Euler tangent points**: `(∂_i g, (∂_i Q) / Q)` solves the linearized system. -/
theorem linTangent_euler (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (i : Fin m) : LinTangent p (eulerTarget p i) (eulerVar p i) :=
  (isTangentAt_dual (eulerHom m i) (fun r => fst_eulerDual m i r) p).linTangent

/-- The entries of `∂_i g`. -/
theorem eulerTarget_apply (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (i : Fin m) (r c : Fin n) :
    eulerTarget p i r c 0 0 = euler m i (p.T r c 0 0) := by
  simp [eulerTarget, epsMat, epsBlk, eulerHom, snd_eulerDual]

/-- The entries of `(∂_i Q) / Q`. -/
theorem eulerVar_apply (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (i : Fin m) (j : Fin (outLen n a a' z)) :
    eulerVar p i j 0 0 = euler m i (p.outBlocks j 0 0) / p.outBlocks j 0 0 := by
  have hu := p.isUnit_outBlocks j
  have e : (p.outBlocks j * Ring.inverse (p.outBlocks j)) 0 0 =
      (1 : Matrix (Fin 1) (Fin 1) (IterPuiseux m)) 0 0 := by
    rw [Ring.mul_inverse_cancel _ hu]
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at e
  rw [eulerVar, Matrix.mul_apply, Fin.sum_univ_one, eq_div_iff (left_ne_zero_of_mul_eq_one e),
    mul_assoc, mul_comm _ (p.outBlocks j 0 0), e, mul_one]
  simp [epsBlk, eulerHom, snd_eulerDual]

/-- The Euler variations of the list `Q` are integral. -/
theorem eulerVar_mem (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (i : Fin m) (j : Fin (outLen n a a' z)) :
    eulerVar p i j 0 0 ∈ integers m := by
  have hu := p.isUnit_outBlocks j
  have e : (p.outBlocks j * Ring.inverse (p.outBlocks j)) 0 0 =
      (1 : Matrix (Fin 1) (Fin 1) (IterPuiseux m)) 0 0 := by
    rw [Ring.mul_inverse_cancel _ hu]
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at e
  rw [eulerVar_apply]
  exact euler_div_mem_integers _ i (left_ne_zero_of_mul_eq_one e)

/-- The positions of `ℚ^N` matched with the lower positions. -/
noncomputable def lowerEquiv (n : ℕ) : Fin (numLower n) ≃ LowerPos n :=
  (Fintype.equivFin (LowerPos n)).symm

/-- **The input matrix `L_g`**: `(∂_i g_e) / g_e` for the lower position `e` matched with `k`. -/
noncomputable def eulerLogMatrix (T : Matrix (Fin n) (Fin n) (IterPuiseux m)) :
    Matrix (Fin (numLower n)) (Fin m) (IterPuiseux m) :=
  fun k i => euler m i (T (lowerEquiv n k).row (lowerEquiv n k).col) /
    T (lowerEquiv n k).row (lowerEquiv n k).col

/-- **An integral matrix whose reduction has independent rational rows has an integral right
inverse**: if `Ω̄ = L̄` has independent rows, then `Ω̄ Ω̄ᵀ` is invertible, so `L Ωᵀ` is a unit
(`exists_integral_inv`) and `Ωᵀ (L Ωᵀ)⁻¹` is a right inverse of `L`. -/
theorem exists_integral_rightInv {d e : ℕ} (L : Matrix (Fin d) (Fin e) (IterPuiseux m))
    (hL : ∀ k i, L k i ∈ integers m) (Ω : Matrix (Fin d) (Fin e) ℚ)
    (hres : ∀ k i, residue m ⟨L k i, hL k i⟩ = (Ω k i : ℂ))
    (hΩ : LinearIndependent ℚ fun k => Ω k) :
    ∃ Linv : Matrix (Fin e) (Fin d) (IterPuiseux m), (∀ i k, Linv i k ∈ integers m) ∧
      L * Linv = 1 := by
  set W : Matrix (Fin e) (Fin d) (IterPuiseux m) :=
    fun i k => algebraMap ℂ (IterPuiseux m) (Ω k i : ℂ) with hW
  have hWm : ∀ i k, W i k ∈ integers m := fun i k => algebraMap_mem_integers m _
  -- The Gram matrix `Ω Ωᵀ` of independent rows is invertible.
  have hG : LinearIndependent ℚ fun k => (Ω * Ωᵀ) k := by
    refine linearIndependent_row_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 fun h0 => ?_))
    obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : Ωᵀ *ᵥ v = 0 := by
      refine dotProduct_self_eq_zero.1 ?_
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hGv, dotProduct_zero]
    refine hv (funext fun k => Fintype.linearIndependent_iff.1 hΩ v ?_ k)
    rw [Matrix.mulVec_transpose] at h1
    ext i
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun h1 i
  have hLW : ∀ k k', (L * W) k k' ∈ integers m := fun k k' => by
    rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hL k i) (hWm i k')
  have hres' : ∀ k k', residue m ⟨(L * W) k k', hLW k k'⟩ = ((Ω * Ωᵀ) k k' : ℂ) := by
    intro k k'
    let x : integers m := ∑ i, ⟨L k i, hL k i⟩ * ⟨W i k', hWm i k'⟩
    rw [show (⟨(L * W) k k', hLW k k'⟩ : integers m) = x from Subtype.ext (by
      simp only [x, Matrix.mul_apply]
      rw [← (integers m).subtype_apply, map_sum]
      rfl)]
    simp only [x, map_sum, map_mul, hres, hW, residue_algebraMap, Matrix.mul_apply,
      Matrix.transpose_apply]
    push_cast
    rfl
  obtain ⟨S, hS, hLS⟩ := exists_integral_inv (L * W) hLW (Ω * Ωᵀ) hres' hG
  refine ⟨W * S, fun i k => ?_, by rw [← Matrix.mul_assoc, hLS]⟩
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hWm i j) (hS j k)

/-- **`L_g` has an integral right inverse**: at a valued target with independent values in
`ℚ^m`. For `m = N` it is the inverse: `L_g` is a unit. -/
theorem exists_eulerLogMatrix_inv {ω : LowerPos n → Fin m → ℚ}
    (hω : LinearIndependent ℚ ω) {T : Matrix (Fin n) (Fin n) (IterPuiseux m)}
    (hT : IsValuedTarget ω T) :
    ∃ Linv : Matrix (Fin m) (Fin (numLower n)) (IterPuiseux m),
      (∀ i k, Linv i k ∈ integers m) ∧ eulerLogMatrix T * Linv = 1 := by
  refine exists_integral_rightInv (eulerLogMatrix T) (fun k i => euler_div_mem_integers _ i
    (hT.2 (lowerEquiv n k)).1) (fun k i => ω (lowerEquiv n k) i) (fun k i => ?_)
    (hω.comp _ (lowerEquiv n).injective)
  rw [show (⟨eulerLogMatrix T k i, _⟩ : integers m) = ⟨_, euler_div_mem_integers _ i
    (hT.2 (lowerEquiv n k)).1⟩ from rfl, residue_euler_div _ i (hT.2 (lowerEquiv n k)).1,
    (hT.2 (lowerEquiv n k)).2]

end Counting
