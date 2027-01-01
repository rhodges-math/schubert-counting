module

public import SchubertCounting.Paper.CountingGenTextLemma
public import SchubertCounting.Paper.CountingGenTextGauss

/-! # Proposition 5.29 for an arbitrary central division algebra

Let `D` be a central division algebra of degree `h` over `F` with a fixed splitting isomorphism
`e : F_spl ⊗_F D ≅ Mat_h(F_spl)`, let `z = (z_i)_{i ∈ ι}` be central indeterminates, `Γ` a totally
ordered abelian group and `γ ∈ Γ^ι`. The Gauss valuations are
`μ = fractionGaussValue (gaussCosts γ)` on `D(z) = Frac D ι` (trivial on `D`) and
`ν = weightedGaussFrac zeroValuation (gaussCosts γ)` on `F_spl(z)` (trivial on `F_spl`).

* `splitRep`: `D → Mat_h(F_spl)`, `d ↦ e(1 ⊗ d)`; `splitRep_injective`.
* `generic_gen`: **Proposition 5.29**.
-/

@[expose] public section

namespace Counting.GenText

open TensorProduct MvPolynomial CentralMultivar GaussSeries Matrix

noncomputable section

variable {F D Fs : Type*} [Field F] [DivisionRing D] [Algebra F D] [Field Fs] [Algebra F Fs]
variable {h : ℕ}

/-- The splitting representation `D → Mat_h(F_spl)`, `d ↦ e(1 ⊗ d)`. -/
def splitRep (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) :
    D →+* Matrix (Fin h) (Fin h) Fs :=
  ((e.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight).toRingHom

/-- The splitting representation sends `d` to `e(1 ⊗ d)`. -/
theorem splitRep_apply (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) (d : D) :
    splitRep e d = e (1 ⊗ₜ d) := rfl

/-- A splitting isomorphism of a finite-dimensional division algebra has positive degree. -/
theorem pos_of_split [FiniteDimensional F D] (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) :
    0 < h := by
  have hpos : 0 < Module.finrank F D := Module.finrank_pos
  rw [finrank_of_split e] at hpos
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos

/-- The splitting representation is injective. -/
theorem splitRep_injective [FiniteDimensional F D]
    (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) : Function.Injective (splitRep e) := by
  have : NeZero h := ⟨(pos_of_split e).ne'⟩
  exact (splitRep e).injective

section Embedding

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "FsZ" => FractionRing (MvPolynomial ι Fs)

attribute [local instance] fracAlgebraT towerT

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
private theorem splitPolynomial_eq_splitHomT (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs)
    (P : Polys D ι) :
    splitCentralPolynomial (splitRep e) P = splitHomT ι e (1 ⊗ₜ evalT F D ι P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, TensorProduct.tmul_zero, map_zero]
  | add P Q hP hQ => rw [map_add, hP, hQ, map_add, TensorProduct.tmul_add, map_add]
  | single α d =>
    rw [evalT_single_tmul, splitHomT_tmul, map_one, one_mul]
    ext i j
    change algebraMap (MvPolynomial ι Fs) FsZ (OrderPrice.splitTensorPolynomial
      (AddMonoidAlgebra.mapRingHom (ι →₀ ℕ) (splitRep e) (AddMonoidAlgebra.single α d)) i j) = _
    rw [AddMonoidAlgebra.mapRingHom_single, OrderPrice.splitTensorPolynomial_single,
      Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, Pi.algebraMap_apply, Matrix.map_apply,
      splitRep_apply, RingHom.algebraMap_toAlgebra, fracMapT, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply, MvPolynomial.map_monomial, map_one,
      IsScalarTower.algebraMap_apply Fs (MvPolynomial ι Fs) FsZ, ← map_mul,
      MvPolynomial.algebraMap_eq, mul_comm, MvPolynomial.C_mul_monomial, mul_one]

end Embedding

variable {Γ ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

/-- **Proposition 5.29.** Let `D` be a central division algebra of degree `h` over `F` with a
fixed splitting isomorphism `e : F_spl ⊗_F D ≅ Mat_h(F_spl)`, let `z = (z_i)_{i ∈ ι}` be central
indeterminates, `Γ` a totally ordered abelian group and `γ ∈ Γ^ι`. Let `μ` on `D(z)` and `ν` on
`F_spl(z)` be the Gauss valuations, trivial on `D` and on `F_spl`, with `μ(z_i) = ν(z_i) = γ_i`,
and let `(A_ij)` be the image of `A ∈ D(z)` in `Mat_h(F_spl(z))`. Then
(i) `μ(A) = min_{ij} ν(A_ij)` and (ii) `ν(det(A_ij)) = h μ(A)`. -/
theorem generic_gen [FiniteDimensional F D]
    (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) (γ : ι → Γ) (A : Frac D ι) :
    let μ := fractionGaussValue (D := D) (gaussCosts γ)
    let ν := weightedGaussFrac (zeroValuation (K := Fs)) (gaussCosts γ)
    let M := splitCentralFraction (splitRep e) A
    μ A = (Finset.univ.inf fun ij : Fin h × Fin h => ν (M ij.1 ij.2)) ∧ ν M.det = h • μ A := by
  have : NeZero h := ⟨(pos_of_split e).ne'⟩
  have hA := splitFraction_gauss (splitRep e) (splitRep_injective e) (gaussCosts γ) A
  rw [Fintype.card_fin] at hA
  exact ⟨hA.1.symm, hA.2⟩

end

end Counting.GenText
