module

public import SchubertCounting.Paper.CountingPrimeTheta
public import SchubertCounting.Paper.CountingLatticeLeading
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The line of substitutions over `K[θ]`

The entries of `H_ℓ(θ)`, `E_{0,ℓ}(θ)` and `Σ_ℓ` of the leading-data test are Laurent series whose
coefficients are polynomials in `θ`: the same formulas over `K[θ]` (`thetaPencilP`, `thetaObsP`,
`thetaSigmaP`) give them after `K[θ] → K(θ)` (`thetaPencilP_map` etc.).

At `θ = 0` the letters become `π^{a_i} I_ℓ`, so the matrices become `H_sc ⊗ I_ℓ`, `E_sc ⊗ I_ℓ`,
`Σ ⊗ I_ℓ` for the scalar square `H_sc = ∑_f π^{b_f} B_f((π^{a_i})_i)` over `K((π))` and the scalar
observations (`scalarSq`, `scalarObs`, `scalarSigma`; `thetaPencilP_zero` etc.): at `θ = 0` we
recover the scalar substitution `U_i = 1` repeated `ℓ` times.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Polynomial
open scoped Kronecker

/-- Evaluation of noncommutative polynomials commutes with ring homomorphisms. -/
private theorem ncEval_hom {k R S : Type*} [Field k] [Ring R] [Ring S] {r : ℕ} (φ : R →+* S)
    (c : k →+* R) (X : Fin r → R) (p : NCPoly k r) :
    φ (ncEval c X p) = ncEval (φ.comp c) (φ ∘ X) p := by
  rw [ncEval, ncEval, map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_mul, map_list_prod, List.map_map]
  rfl

namespace OptData

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F] (P : OptData k r s F)
variable {K : Type*} [Field K] [Algebra k K] {ℓ : ℕ}

/-- The constants `𝕜 → Mat_ℓ(K[θ]((π)))`. -/
noncomputable def thetaConstP : k →+* Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K[X]) :=
  (algebraMap (LaurentSeries K[X]) _).comp
    (HahnSeries.C.comp ((algebraMap K K[X]).comp (algebraMap k K)))

/-- The letters `π^{a_i} U_i(θ)` over `K[θ]`. -/
noncomputable def thetaLetterP (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (i : Fin r) :
    Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K[X]) := fun p q =>
  HahnSeries.single (P.a i) ((if p = q then 1 else 0) +
    Polynomial.X * (Polynomial.C (Z i p q) - if p = q then 1 else 0))

/-- `H_ℓ(θ)` over `K[θ]`. -/
noncomputable def thetaPencilP (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    Matrix (Fin s × Fin ℓ) (Fin s × Fin ℓ) (LaurentSeries K[X]) :=
  flatMat fun i j => ∑ f, HahnSeries.single (P.b f) (1 : K[X]) •
    ncEval (thetaConstP (k := k) (K := K)) (P.thetaLetterP Z) (P.B f i j)

/-- `E_{0,ℓ}(θ)` over `K[θ]`. -/
noncomputable def thetaObsP {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    Matrix (Fin t × Fin ℓ) (Fin s × Fin ℓ) (LaurentSeries K[X]) :=
  flatMat fun i j => HahnSeries.single (e0 i) (1 : K[X]) •
    ncEval (thetaConstP (k := k) (K := K)) (P.thetaLetterP Z) (E0 i j)

/-- `Σ_ℓ` over `K[θ]`. -/
noncomputable def thetaSigmaP :
    Matrix (Fin s × Fin ℓ) (Fin s × Fin ℓ) (LaurentSeries K[X]) :=
  flatMat fun i j => if i = j then HahnSeries.single (P.g i) (1 : K[X]) • 1 else 0

private theorem thetaConstP_map :
    (toRatL (K := K)).mapMatrix.comp (thetaConstP (k := k) (K := K) (ℓ := ℓ)) =
      thetaConst (k := k) (K := K) := by
  ext x p q
  simp only [thetaConstP, thetaConst, RingHom.coe_comp, Function.comp_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split_ifs
  · simp only [Algebra.algebraMap_self, RingHomCompTriple.comp_apply]
    rw [lsMap_C, IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  · exact map_zero _

omit [Fintype F] [Algebra k K] in
private theorem thetaLetterP_map (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    (toRatL (K := K)).mapMatrix ∘ P.thetaLetterP Z = P.thetaLetter Z := by
  funext i
  ext p q
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, thetaLetterP,
    thetaLetter, lsMap_single]
  congr 1
  split_ifs
  · simp [RatFunc.algebraMap_X]
  · simp only [RatFunc.algebraMap_X, map_mul, sub_zero, zero_add]
    rw [RatFunc.algebraMap_C]
    rfl

omit [Fintype F] in
private theorem ncEval_thetaP (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (x : NCPoly k r)
    (p q : Fin ℓ) :
    toRatL ((ncEval (thetaConstP (k := k) (K := K)) (P.thetaLetterP Z) x) p q) =
      (ncEval (thetaConst (k := k) (K := K)) (P.thetaLetter Z) x) p q := by
  have h := ncEval_hom (toRatL (K := K)).mapMatrix (thetaConstP (k := k) (K := K) (ℓ := ℓ))
    (P.thetaLetterP Z) x
  rw [thetaConstP_map, thetaLetterP_map] at h
  exact congrFun (congrFun h p) q

/-- `H_ℓ(θ)` is the image of its version over `K[θ]`. -/
theorem thetaPencilP_map (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    (P.thetaPencilP Z).map toRatL = P.thetaPencil Z := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [thetaPencilP, thetaPencil, flatMat, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, lsMap_single, map_one, ncEval_thetaP]

omit [Fintype F] in
/-- `E_{0,ℓ}(θ)` is the image of its version over `K[θ]`. -/
theorem thetaObsP_map {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    (P.thetaObsP E0 e0 Z).map toRatL = P.thetaObs E0 e0 Z := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [thetaObsP, thetaObs, flatMat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, lsMap_single, map_one, ncEval_thetaP]

omit [Fintype F] [Algebra k K] in
/-- `Σ_ℓ` is the image of its version over `K[θ]`. -/
theorem thetaSigmaP_map :
    (P.thetaSigmaP (K := K) (ℓ := ℓ)).map toRatL = P.thetaSigma (K := K) (ℓ := ℓ) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [thetaSigmaP, thetaSigma, flatMat, Matrix.map_apply]
  split_ifs <;> simp [Matrix.smul_apply, Matrix.one_apply, lsMap_single, apply_ite]

end OptData

end Counting
