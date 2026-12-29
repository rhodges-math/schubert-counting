import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Monomial maps of a torus

For a commutative group `M` (in practice the units `Kˣ` of a field) and an integer matrix `P`
with rows indexed by `m` and columns by `n`, the monomial map sends `x : n → M` to
`x ^ P : m → M`, `(x ^ P) i = ∏ j, x j ^ P i j`.

The monomial map of a product of matrices is the composite of the monomial maps, and the
identity matrix gives the identity. Hence an invertible integer matrix gives an automorphism
of the torus `n → M`: these are the monomial changes of torus coordinates.
-/

namespace TorusEquations

open Matrix

variable {M : Type*} [CommGroup M]

/-- A power with exponent a finite sum is the product of the powers. -/
theorem zpow_finset_sum {ι : Type*} (s : Finset ι) (a : M) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, zpow_add, ih]

variable {l m n : Type*} [Fintype n]

/-- The monomial map `x ↦ x ^ P`, with `(x ^ P) i = ∏ j, x j ^ P i j`. -/
def monomialMap (P : Matrix m n ℤ) (x : n → M) : m → M := fun i => ∏ j, x j ^ P i j

/-- The coordinates of `x ^ P`. -/
theorem monomialMap_apply (P : Matrix m n ℤ) (x : n → M) (i : m) :
    monomialMap P x i = ∏ j, x j ^ P i j := rfl

/-- The monomial map is a group homomorphism of tori. -/
def monomialHom (P : Matrix m n ℤ) : (n → M) →* (m → M) where
  toFun := monomialMap P
  map_one' := by funext i; simp [monomialMap]
  map_mul' x y := by funext i; simp [monomialMap, mul_zpow, Finset.prod_mul_distrib]

/-- The homomorphism `monomialHom P` is the monomial map of `P`. -/
@[simp] theorem monomialHom_apply (P : Matrix m n ℤ) (x : n → M) :
    monomialHom P x = monomialMap P x := rfl

/-- The monomial map of a product of matrices is the composite of the monomial maps. -/
theorem monomialMap_mul [Fintype m] (P : Matrix l m ℤ) (Q : Matrix m n ℤ) (x : n → M) :
    monomialMap (P * Q) x = monomialMap P (monomialMap Q x) := by
  funext i
  simp only [monomialMap, Matrix.mul_apply]
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [zpow_finset_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm]

/-- The identity matrix gives the identity monomial map. -/
theorem monomialMap_one [DecidableEq n] (x : n → M) : monomialMap (1 : Matrix n n ℤ) x = x := by
  funext i
  rw [monomialMap, Finset.prod_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne' hj])
    (by simp)]
  simp

/-- A diagonal matrix gives the coordinatewise powers. -/
theorem monomialMap_diagonal [DecidableEq n] (δ : n → ℤ) (x : n → M) (i : n) :
    monomialMap (Matrix.diagonal δ) x i = x i ^ δ i := by
  rw [monomialMap, Finset.prod_eq_single i
    (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]) (by simp)]
  simp

variable [DecidableEq n]

/-- An invertible integer matrix gives an automorphism of the torus, a monomial change of
coordinates. -/
def monomialEquiv (U : GL n ℤ) : (n → M) ≃* (n → M) where
  toFun := monomialMap (U : Matrix n n ℤ)
  invFun := monomialMap (↑U⁻¹ : Matrix n n ℤ)
  left_inv x := by
    rw [← monomialMap_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, monomialMap_one]
  right_inv x := by
    rw [← monomialMap_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, monomialMap_one]
  map_mul' x y := (monomialHom (U : Matrix n n ℤ)).map_mul x y

/-- The automorphism `monomialEquiv U` is the monomial map of `U`. -/
@[simp] theorem monomialEquiv_apply (U : GL n ℤ) (x : n → M) :
    monomialEquiv U x = monomialMap (U : Matrix n n ℤ) x := rfl

end TorusEquations
