module

public import SchubertCounting.Paper.CountingLatticeFinite

/-!
# Leading data by matrix evaluation (statement)

Data: `P` as in `OptData`, so that `H = ∑_f A_f`, and a matrix `E_0` with `s` columns whose row
`i` is `π^{e_i}` times `φ_a` of a polynomial row (`obsMat`). For a size `ℓ`, a finite extension `K`
of `𝕜` and `Z_i ∈ Mat_ℓ(K)`, the letters are evaluated at `U_i(θ) = I_ℓ + θ(Z_i - I_ℓ)` over
`K(θ)`, with their costs: `U_i ↦ π^{a_i} U_i(θ)` in `Mat_ℓ(K(θ)((π)))` (`thetaLetter`). This
gives `H_ℓ(θ)`, `E_{0,ℓ}(θ)` and `Σ_ℓ = Σ ⊗ I_ℓ` (`thetaPencil`, `thetaObs`, `thetaSigma`).

`LeadingData` is the mathematical content of the leading data by matrix evaluation: for bases of
a feasible pair `(V, R)` of the normal form `φ_a(L) D_0` with `Σ𝒪^s ⊆ R` and `d = vol R - vol V`,
if `HV = R` and `E_0 V` consists of integral columns, then there are `ℓ ≥ 1`, `K` and `Z_i` such
that `det H_ℓ(θ)` has order `ℓ d` (so `χ(θ) = [π^{ℓd}] det H_ℓ(θ) ≠ 0`) and
`E_{0,ℓ}(θ) H_ℓ(θ)⁻¹ Σ_ℓ` is integral (its reduction is `C_Σ(θ)`). The algorithmic assertions
(the deterministic polynomial-time tests of the two conditions, and the computation of `Z_i`,
`χ` and `C_Σ` as coefficient lists) are stated with the polynomial-time layer.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

namespace OptData

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F] (P : OptData k r s F)

/-- `E_0` over `𝔻((π))`: row `i` is `π^{e_i}` times the row `E_i((π^{a_j} U_j)_j)`. -/
noncomputable def obsMat {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ) :
    Matrix (Fin t) (Fin s) (Laur (SkewD k r)) := fun i j =>
  piPow (e0 i) * ncEval (constL k r) (letterL k r P.a) (E0 i j)

variable {K : Type*} [Field K] [Algebra k K] {ℓ : ℕ}

/-- The constants `𝕜 → Mat_ℓ(K(θ)((π)))`. -/
noncomputable def thetaConst : k →+* Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (RatFunc K)) :=
  (algebraMap (LaurentSeries (RatFunc K)) _).comp
    (HahnSeries.C.comp ((algebraMap K (RatFunc K)).comp (algebraMap k K)))

/-- The letters at `U_i(θ) = I_ℓ + θ(Z_i - I_ℓ)` and costs `a`: `π^{a_i} U_i(θ)`. -/
noncomputable def thetaLetter (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (i : Fin r) :
    Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (RatFunc K)) := fun p q =>
  HahnSeries.single (P.a i) ((if p = q then 1 else 0) +
    RatFunc.X * (algebraMap K (RatFunc K) (Z i p q) - if p = q then 1 else 0))

/-- `H_ℓ(θ) = ∑_f A_{f,ℓ}(θ)` as a matrix of size `sℓ`. -/
noncomputable def thetaPencil (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    Matrix (Fin s × Fin ℓ) (Fin s × Fin ℓ) (LaurentSeries (RatFunc K)) :=
  flatMat fun i j => ∑ f, HahnSeries.single (P.b f) (1 : RatFunc K) •
    ncEval (thetaConst (K := K)) (P.thetaLetter Z) (P.B f i j)

/-- `E_{0,ℓ}(θ)` as a matrix of size `tℓ × sℓ`. -/
noncomputable def thetaObs {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    Matrix (Fin t × Fin ℓ) (Fin s × Fin ℓ) (LaurentSeries (RatFunc K)) :=
  flatMat fun i j => HahnSeries.single (e0 i) (1 : RatFunc K) •
    ncEval (thetaConst (K := K)) (P.thetaLetter Z) (E0 i j)

/-- `Σ_ℓ = Σ ⊗ I_ℓ`. -/
noncomputable def thetaSigma :
    Matrix (Fin s × Fin ℓ) (Fin s × Fin ℓ) (LaurentSeries (RatFunc K)) :=
  flatMat fun i j => if i = j then HahnSeries.single (P.g i) (1 : RatFunc K) • 1 else 0

/-- **Leading data by matrix evaluation** (mathematical content) for the data `P` and `E_0`. -/
def LeadingData {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ) : Prop :=
  ∀ (V R : Set (Fin s → Laur (SkewD k r))) (vV vR : ℤ), P.IsFeasible V R →
    HasNormalBasis P.a V → HasNormalBasis P.a R → latOf P.sigmaMat ⊆ R →
    HasVol V vV → HasVol R vR → (fun x => P.pencilSum *ᵥ x) '' V = R →
    (∀ x ∈ V, ∀ i, IsIntL ((P.obsMat E0 e0 *ᵥ x) i)) →
    ∃ (ℓ : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K), 0 < ℓ ∧
      (P.thetaPencil Z).det ≠ 0 ∧ (P.thetaPencil Z).det.order = ℓ * (vR - vV) ∧
      ∀ p q, ∀ u < 0,
        ((P.thetaObs E0 e0 Z * (P.thetaPencil Z)⁻¹ * P.thetaSigma (K := K) (ℓ := ℓ)) p q).coeff u
          = 0

end OptData

end Counting
