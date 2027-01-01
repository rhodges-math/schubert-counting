module

public import Mathlib.RingTheory.Derivation.Basic
public import SchubertCounting.Paper.CountingFullDifferentialExchange

/-! # Logarithmic differentiation of a pivot exchange square -/

@[expose] public section

namespace Counting.FullDifferential

open scoped TensorProduct

variable {k K V : Type*} [CommRing k] [Field K] [Algebra k K] [AddCommGroup V]
    [Module K V] [Module k V]

/-- The logarithmic differential of a nonzero scalar, with value zero at zero. -/
def logDerivative (D : Derivation k K V) (x : K) : V := x⁻¹ • D x

/-- The logarithmic derivative of `1` is zero. -/
@[simp]
theorem logDerivative_one (D : Derivation k K V) : logDerivative D 1 = 0 := by
  simp [logDerivative, D.map_one_eq_zero]

/-- The sign of a nonzero scalar has zero logarithmic differential. -/
@[simp] theorem logDerivative_neg (D : Derivation k K V) (x : K) :
    logDerivative D (-x) = logDerivative D x := by
  simp [logDerivative]

/-- The logarithmic derivative of a product is the sum of the logarithmic derivatives. -/
theorem logDerivative_mul (D : Derivation k K V) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDerivative D (x * y) = logDerivative D x + logDerivative D y := by
  have h₁ : (x * y)⁻¹ * x = y⁻¹ := by field_simp
  have h₂ : (x * y)⁻¹ * y = x⁻¹ := by field_simp
  unfold logDerivative
  rw [D.leibniz, smul_add, smul_smul, smul_smul, h₁, h₂, add_comm]

/-- The logarithmic derivative of an inverse is the negative. -/
theorem logDerivative_inv (D : Derivation k K V) {x : K} (hx : x ≠ 0) :
    logDerivative D x⁻¹ = -logDerivative D x := by
  have h := logDerivative_mul D hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, logDerivative_one] at h
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_comm, ← h]

/-- The change from the logarithmic differential of `y` to that of `x+y`
is a scalar multiple of the difference between those of `x` and `y`. -/
theorem logDerivative_add_delta (D : Derivation k K V) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    logDerivative D (x + y) - logDerivative D y =
      (x / (x + y)) • (logDerivative D x - logDerivative D y) := by
  have h₁ : x / (x + y) * x⁻¹ = (x + y)⁻¹ := by field_simp
  have h₂ : x / (x + y) * y⁻¹ = y⁻¹ - (x + y)⁻¹ := by field_simp; ring
  unfold logDerivative
  rw [map_add, smul_add, smul_sub, smul_smul, smul_smul, h₁, h₂, sub_smul]
  abel

/-- A zero exchange coefficient keeps the pivot differentials fixed. -/
noncomputable def logPivotReflect (D : Derivation k K V) (x : K) (a : V × V) : V × V := by
  classical
  exact if x = 0 then a else pivotReflect (logDerivative D x) a

/-- The reflection keeps the sum of the two pivot differentials. -/
theorem logPivotReflect_sum (D : Derivation k K V) (x : K) (a : V × V) :
    (logPivotReflect D x a).1 + (logPivotReflect D x a).2 = a.1 + a.2 := by
  classical
  by_cases h : x = 0
  · simp [logPivotReflect, h]
  · simp [logPivotReflect, h, pivotReflect_sum]

/-- The square with omission coefficient `q` and row coefficients `z` and
`z+q` has equal logarithmic route costs in any characteristic. -/
theorem logPivotSquare_cost (D : Derivation k K V) (z : K) {q : K} (hq : q ≠ 0) (a : V × V) :
    let b := logPivotReflect D z a
    let a' := logPivotReflect D q a
    let b' := logPivotReflect D (z + q) a'
    logEdgeCost (R := K) a b + logEdgeCost b b' =
      logEdgeCost a a' + logEdgeCost a' b' := by
  classical
  intro b a' b'
  by_cases hz : z = 0
  · have hb : b = a := by simp [b, logPivotReflect, hz]
    have he : b' = a := by
      simpa only [b', a', hz, zero_add, logPivotReflect, ite_eq_right hq] using
        pivotReflect_involutive (logDerivative D q) a
    rw [hb, he, logEdgeCost_reverse a a' (logPivotReflect_sum D q a)]
    simp
  by_cases hzq : z + q = 0
  · have hzneg : z = -q := eq_neg_iff_add_eq_zero.mpr hzq
    have hb : b = a' := by
      simp only [b, a', logPivotReflect, ite_eq_right hz, ite_eq_right hq]
      rw [hzneg, logDerivative_neg]
    rw [hb]
  change logEdgeCost (R := K) a (logPivotReflect D z a) +
      logEdgeCost (logPivotReflect D z a) (logPivotReflect D (z + q) (logPivotReflect D q a)) =
    logEdgeCost a (logPivotReflect D q a) +
      logEdgeCost (logPivotReflect D q a) (logPivotReflect D (z + q) (logPivotReflect D q a))
  simp only [logPivotReflect, ite_eq_right hz, ite_eq_right hq, ite_eq_right hzq]
  apply sub_eq_zero.mp
  rw [logEdgeCost_reflection_square, logDerivative_add_delta D hz hq hzq,
    TensorProduct.smul_tmul, sub_self]

end Counting.FullDifferential
