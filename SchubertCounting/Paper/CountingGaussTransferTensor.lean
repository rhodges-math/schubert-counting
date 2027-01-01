module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import SchubertCounting.Paper.CountingGaussTransferAnchor
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Tensor action and independent anchor coordinates

In row order the second tensor factor acts by its transpose on the right.
Splitting each anchor into independent scalar coordinates preserves the
entrywise Gauss lower bounds for the anchor-to-target blocks.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial
open scoped Kronecker

/-- In the row-wise tensor order, the matrix `A ⊗ B` sends a rectangular
matrix `X` to `A * X * Bᵀ`. -/
theorem kronecker_mulVec_row_vec {R l m n p : Type*} [NonUnitalCommSemiring R]
    [Fintype m] [Fintype n] (A : Matrix l m R) (B : Matrix p n R) (X : Matrix m n R) :
    (A ⊗ₖ B) *ᵥ Xᵀ.vec = (A * X * Bᵀ)ᵀ.vec := by
  rw [kronecker_mulVec_vec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

variable {K Γ σ ι : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [Fintype σ] [Fintype ι]

/-- An anchored sum over a common denominator has value at most the value
of each anchored summand. Each indeterminate can index one matrix coordinate
of one anchor. -/
theorem weightedGaussFrac_anchored_sum_le_term (ν : AddValuation K (WithTop Γ))
    (w : ((σ ⊕ ι) →₀ ℕ) →+ Γ) (f : ι → MvPolynomial σ K)
    (d : MvPolynomial (σ ⊕ ι) K) (i : ι) :
    let φ := algebraMap (MvPolynomial (σ ⊕ ι) K) (FractionRing (MvPolynomial (σ ⊕ ι) K))
    let a (j : ι) := (φ (rename Sum.inl (f j)) / φ d) * φ (MvPolynomial.X (Sum.inr j))
    weightedGaussFrac ν w (∑ j, a j) ≤ weightedGaussFrac ν w (a i) := by
  let φ := algebraMap (MvPolynomial (σ ⊕ ι) K) (FractionRing (MvPolynomial (σ ⊕ ι) K))
  let a (j : ι) := (φ (rename Sum.inl (f j)) / φ d) * φ (MvPolynomial.X (Sum.inr j))
  let g (j : ι) := rename Sum.inl (f j) * MvPolynomial.X (Sum.inr j)
  have ha (j : ι) : a j = φ (g j) / φ d := by
    simp only [a, g, map_mul, div_eq_mul_inv]
    ring
  have hs : ∑ j, a j = φ (anchoredNumerator f) / φ d := by
    simp only [ha, anchoredNumerator, map_sum, div_eq_mul_inv, Finset.sum_mul, g]
  change weightedGaussFrac ν w (∑ j, a j) ≤ weightedGaussFrac ν w (a i)
  rw [hs, ha, div_eq_mul_inv, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul,
    weightedGaussFrac_algebraMap, weightedGaussFrac_algebraMap, weightedGauss_anchoredNumerator]
  exact add_le_add (Finset.inf_le (Finset.mem_univ i)) le_rfl

end Counting
