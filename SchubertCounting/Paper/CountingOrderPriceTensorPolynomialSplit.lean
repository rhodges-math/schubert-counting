module

public import SchubertCounting.Paper.CountingTensorGaussCost
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Splitting a tensor polynomial into its scalar polynomial entries -/

@[expose] public section

namespace Counting.OrderPrice

open Finset GaussSeries Matrix MvPolynomial Multiplicative SkewFields

noncomputable section

variable {K ι β : Type*} [Field K] [Fintype β] [DecidableEq β]

local notation "E" => (ι →₀ ℕ)
local notation "P" => MvPolynomial ι K

/-- A central polynomial with matrix coefficients gives a matrix of scalar polynomials. -/
def splitTensorPolynomial : AddMonoidAlgebra (Matrix β β K) E →+* Matrix β β P :=
  AddMonoidAlgebra.liftNCRingHom MvPolynomial.C.mapMatrix
    ((Matrix.scalar β).toMonoidHom.comp (AddMonoidAlgebra.of K E))
    (fun _ _ => (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm)

/-- Splitting a matrix monomial gives the monomials of its entries. -/
@[simp] theorem splitTensorPolynomial_single (e : E) (C : Matrix β β K) (i j : β) :
    splitTensorPolynomial (AddMonoidAlgebra.single e C) i j = monomial e (C i j) := by
  rw [splitTensorPolynomial, AddMonoidAlgebra.liftNCRingHom_single]
  change (((MvPolynomial.C (σ := ι) : K →+* P).mapMatrix C) *
    (Matrix.scalar β (monomial e (1 : K)))) i j = _
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply,
    MvPolynomial.C_mul_monomial, mul_one]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

variable [LinearOrder ι] [WellFoundedLT ι]

end

end Counting.OrderPrice
