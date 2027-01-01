module

public import SchubertCounting.Paper.CountingPrimeThetaLift

/-!
# The line of substitutions at θ = 0

At `θ = 0` the letters `π^{a_i} U_i(θ)` become `π^{a_i} I_ℓ`, so
`H_ℓ(0) = H_sc ⊗ I_ℓ`, `E_{0,ℓ}(0) = E_sc ⊗ I_ℓ` and `Σ_ℓ = Σ ⊗ I_ℓ` (`thetaPencilP_zero`,
`thetaObsP_zero`, `thetaSigmaP_zero`), for the scalar square `H_sc = ∑_f π^{b_f} B_f((π^{a_i})_i)`
over `K((π))`, the scalar observations `E_sc` and `Σ` (`scalarSq`, `scalarObs`, `scalarSigma`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Polynomial
open scoped Kronecker

private theorem ncEval_hom' {k R S : Type*} [Field k] [Ring R] [Ring S] {r : ℕ} (φ : R →+* S)
    (c : k →+* R) (X : Fin r → R) (p : NCPoly k r) :
    φ (ncEval c X p) = ncEval (φ.comp c) (φ ∘ X) p := by
  rw [ncEval, ncEval, map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_mul, map_list_prod, List.map_map]
  rfl

namespace OptData

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F] (P : OptData k r s F)
variable (K : Type*) [Field K] [Algebra k K] {ℓ : ℕ}

/-- The constants of the scalar substitution, `𝕜 → K((π))`. -/
noncomputable abbrev scalarConst : k →+* LaurentSeries K := HahnSeries.C.comp (algebraMap k K)

/-- The scalar letters `U_i = 1` at costs `a`: `π^{a_i}`. -/
noncomputable def scalarLetter (i : Fin r) : LaurentSeries K := HahnSeries.single (P.a i) 1

/-- **The scalar square** `H_sc = ∑_f π^{b_f} B_f((π^{a_i})_i)` over `K((π))`. -/
noncomputable def scalarSq : Matrix (Fin s) (Fin s) (LaurentSeries K) := fun i j =>
  ∑ f, HahnSeries.single (P.b f) (1 : K) * ncEval (scalarConst K) (P.scalarLetter K) (P.B f i j)

/-- The scalar observations `E_sc`: row `i` is `π^{e_i}` times `E_i((π^{a_j})_j)`. -/
noncomputable def scalarObs {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ) :
    Matrix (Fin t) (Fin s) (LaurentSeries K) := fun i j =>
  HahnSeries.single (e0 i) (1 : K) * ncEval (scalarConst K) (P.scalarLetter K) (E0 i j)

/-- `Σ = diag(π^{g_j})` over `K((π))`. -/
noncomputable def scalarSigma : Matrix (Fin s) (Fin s) (LaurentSeries K) :=
  diagonal fun i => HahnSeries.single (P.g i) 1

variable {K}

omit [Fintype F] in
private theorem ncEval_thetaP_zero (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (x : NCPoly k r)
    (p q : Fin ℓ) :
    atZeroL ((ncEval (thetaConstP (k := k) (K := K)) (P.thetaLetterP Z) x) p q) =
      if p = q then ncEval (scalarConst K) (P.scalarLetter K) x else 0 := by
  have hc : (atZeroL (K := K)).mapMatrix.comp (thetaConstP (k := k) (K := K) (ℓ := ℓ)) =
      (algebraMap (LaurentSeries K) (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K))).comp
        (scalarConst K) := by
    ext y α β
    simp only [thetaConstP, RingHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self,
      RingHomCompTriple.comp_apply]
    split_ifs
    · rw [lsMap_C, coe_evalRingHom, Polynomial.algebraMap_apply, eval_C]
      rfl
    · exact map_zero _
  have hl : (atZeroL (K := K)).mapMatrix ∘ P.thetaLetterP Z =
      (algebraMap (LaurentSeries K) (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K))) ∘
        P.scalarLetter K := by
    funext i
    ext α β
    simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, thetaLetterP,
      lsMap_single, scalarLetter, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coe_evalRingHom]
    split_ifs <;> simp
  have h := ncEval_hom' (atZeroL (K := K)).mapMatrix (thetaConstP (k := k) (K := K) (ℓ := ℓ))
    (P.thetaLetterP Z) x
  rw [hc, hl, ← ncEval_hom'] at h
  have := congrFun (congrFun h p) q
  rw [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  rw [this, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- **`H_ℓ(0) = H_sc ⊗ I_ℓ`.** -/
theorem thetaPencilP_zero (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    (P.thetaPencilP Z).map atZeroL = P.scalarSq K ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) _) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [thetaPencilP, flatMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, lsMap_single, coe_evalRingHom, eval_one,
    ncEval_thetaP_zero, kroneckerMap_apply, scalarSq, Matrix.one_apply]
  by_cases h : α = β
  · simp [h]
  · simp [h]

omit [Fintype F] in
/-- **`E_{0,ℓ}(0) = E_sc ⊗ I_ℓ`.** -/
theorem thetaObsP_zero {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    (P.thetaObsP E0 e0 Z).map atZeroL =
      P.scalarObs K E0 e0 ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) _) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [thetaObsP, flatMat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    lsMap_single, coe_evalRingHom, eval_one, ncEval_thetaP_zero, kroneckerMap_apply, scalarObs,
    Matrix.one_apply]
  by_cases h : α = β
  · simp [h]
  · simp [h]

omit [Fintype F] [Algebra k K] in
/-- **`Σ_ℓ = Σ ⊗ I_ℓ`.** -/
theorem thetaSigmaP_zero :
    (P.thetaSigmaP (K := K) (ℓ := ℓ)).map atZeroL =
      P.scalarSigma K ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) _) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [thetaSigmaP, flatMat, Matrix.map_apply, kroneckerMap_apply, scalarSigma,
    diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all [Matrix.smul_apply, lsMap_single]

end OptData

end Counting
