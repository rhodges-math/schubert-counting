module

public import SchubertCounting.SkewFields.FreeExtensionBasis

/-! # Ground-field basis arithmetic for successive free groups

The constant basis pairs with the original division ring to form a right
coefficient span. Its multiplication follows the ground-field multiplication
table.
-/

@[expose] public section

namespace SkewFields.TwoGroupField

open Matrix Module

noncomputable section

variable {k K ι κ J : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrder ι] [WellFoundedLT ι] [LinearOrder κ] [WellFoundedLT κ] [Fintype J]
  (b : Basis J k K)

local notation "A" => TwoGroupField k ι κ
local notation "B" => TwoGroupField K ι κ
local notation "φ" => (extend (algebraMap k K) : A →+* B)

/-- Combine original division-ring coefficients using the ground-field basis. -/
def coeffSpan : (J → A) →+ B where
  toFun d := ∑ j, const (b j) * φ (d j)
  map_zero' := by simp
  map_add' x y := by simp [map_add, mul_add, Finset.sum_add_distrib]

/-- Expand the ground-field coefficient span. -/
theorem coeffSpan_apply (x : J → A) :
    coeffSpan (ι := ι) (κ := κ) b x = ∑ j, const (b j) * φ (x j) := rfl

/-- The ground-field basis gives unique coefficients over the original division ring. -/
theorem coeffSpan_injective :
    Function.Injective (coeffSpan b : (J → A) →+ B) := by
  intro x y h
  apply sub_eq_zero.mp
  have hz : coeffSpan (ι := ι) (κ := κ) b (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact funext (const_rightIndependent b.linearIndependent (x - y) hz)

/-- Right multiplication by an original coefficient acts coordinatewise. -/
theorem coeffSpan_mul_extend (x : J → A) (a : A) :
    coeffSpan (ι := ι) (κ := κ) b x * φ a = coeffSpan (ι := ι) (κ := κ) b (fun j => x j * a) := by
  simp only [coeffSpan_apply, Finset.sum_mul, map_mul, mul_assoc]

/-- Left multiplication by an original coefficient acts coordinatewise. -/
theorem extend_mul_coeffSpan (a : A) (x : J → A) :
    φ a * coeffSpan (ι := ι) (κ := κ) b x = coeffSpan (ι := ι) (κ := κ) b (fun j => a * x j) := by
  simp only [coeffSpan_apply, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc]
  exact congrArg (· * φ (x j)) ((const_central (b j) (φ a)).eq.symm)

/-- An extended constant has the coordinates of the ground-field basis. -/
theorem const_eq_coeffSpan (c : K) :
    (const c : B) = coeffSpan (ι := ι) (κ := κ) b (fun j => const (b.repr c j)) := by
  conv_lhs => rw [← b.sum_repr c]
  simp only [coeffSpan_apply, map_sum, extend_const, Algebra.smul_def, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← map_mul]
  exact congrArg (const : K →+* B) (mul_comm _ _)

/-- Multiplication by a ground-field constant is multiplication by the ground-field basis matrix. -/
theorem const_mul_coeffSpan (c : K) (x : J → A) :
    const c * coeffSpan (ι := ι) (κ := κ) b x =
      coeffSpan (ι := ι) (κ := κ) b (∑ j, fun i => const (b.repr (c * b j) i) * x j) := by
  rw [map_sum]
  conv_lhs => rw [coeffSpan_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← map_mul, const_eq_coeffSpan b (c * b j), coeffSpan_mul_extend]

/-- The explicit product of coordinate vectors, using the ground-field multiplication table. -/
def coeffProduct (x y : J → A) : J → A :=
  ∑ j, ∑ l, fun i => const (b.repr (b j * b l) i) * (x j * y l)

/-- The coordinate product represents multiplication in the extended division ring. -/
theorem coeffSpan_mul (x y : J → A) :
    coeffSpan (ι := ι) (κ := κ) b x * coeffSpan (ι := ι) (κ := κ) b y =
      coeffSpan (ι := ι) (κ := κ) b (coeffProduct (ι := ι) (κ := κ) b x y) := by
  rw [coeffProduct, map_sum]
  conv_lhs => rw [coeffSpan_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, extend_mul_coeffSpan, const_mul_coeffSpan]

end

end SkewFields.TwoGroupField
