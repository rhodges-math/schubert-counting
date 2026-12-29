import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel

/-! # Tensor identities for adjacent row operations

The braid relation follows when two of the three pair corrections agree. The rank-one
root calculation uses the same two-equal property for the values of a row pair and its sum.
-/

namespace Counting

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The additive tensor correction of an exchange in processing order. -/
def rowSwapTensor (a b correction : V) : V ⊗[ℚ] V := (a - b) ⊗ₜ[ℚ] correction

/-- Interchanging the two rows a second time cancels the tensor correction. -/
theorem rowSwapTensor_add_reverse (a b correction : V) :
    rowSwapTensor a b correction + rowSwapTensor b a correction = 0 := by
  simp only [rowSwapTensor, TensorProduct.sub_tmul]
  abel

/-- The two length-three exchange sequences add the same tensor. -/
theorem rowSwapTensor_braid (a b c x y z t : V) (h : x = y ∨ y = z ∨ z = x) :
    rowSwapTensor a b x + rowSwapTensor (a + x) (c + z) (y + t) + rowSwapTensor b c z =
      rowSwapTensor (b + x) (c + y) (z + t) + rowSwapTensor a c y +
        rowSwapTensor (a + y) (b + z) (x + t) := by
  rcases h with rfl | rfl | h
  · simp only [rowSwapTensor, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  · simp only [rowSwapTensor, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  · subst z
    simp only [rowSwapTensor, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel

/-- The root subgroup identity for a unit lower shear has no excess tensor correction. -/
theorem rootShearTensor_one (a b c d : V) (h : a = b ∨ b = c ∨ c = a) :
    (a - b) ⊗ₜ[ℚ] (a + b - d) + (c - a) ⊗ₜ[ℚ] (c + a - d) =
      (c - b) ⊗ₜ[ℚ] (c + b - d) := by
  rcases h with rfl | rfl | h
  · simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel
  · simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel
  · subst c
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel

end Counting
