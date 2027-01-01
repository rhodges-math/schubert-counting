module

public import SchubertCounting.Paper.CountingTriangleLatticeSquare

/-! # Division-free logarithmic exchange costs -/

@[expose] public section

namespace Counting.FullDifferential

open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An edge changes its second pivot by `b.2 - a.2`. This formula uses no division by two. -/
noncomputable def logEdgeCost (a b : V × V) : V ⊗[R] V :=
  a.1 ⊗ₜ[R] (b.1 - a.1) + a.2 ⊗ₜ[R] (b.2 - a.2) + (b.2 - a.2) ⊗ₜ[R] (b.2 - a.2)

/-- A trivial edge has zero cost. -/
@[simp]
theorem logEdgeCost_self (a : V × V) : logEdgeCost (R := R) a a = 0 := by
  simp [logEdgeCost]

/-- When the two pivot changes sum to zero, the second change determines the cost. -/
theorem logEdgeCost_shift (a : V × V) (t : V) :
    logEdgeCost (R := R) a (a.1 - t, a.2 + t) = (a.2 - a.1 + t) ⊗ₜ[R] t := by
  have h₁ : a.1 - t - a.1 = -t := by abel
  have h₂ : a.2 + t - a.2 = t := by abel
  simp only [logEdgeCost, h₁, h₂, TensorProduct.tmul_neg, TensorProduct.add_tmul,
    TensorProduct.sub_tmul]
  abel

/-- The coordinate sum is kept by a reflected exchange. -/
theorem pivotReflect_sum (u : V) (a : V × V) :
    (pivotReflect u a).1 + (pivotReflect u a).2 = a.1 + a.2 := by
  simp only [pivotReflect]
  abel

private theorem pair_eq_shift {a b : V × V} (h : b.1 + b.2 = a.1 + a.2) :
    b = (a.1 - (b.2 - a.2), a.2 + (b.2 - a.2)) := by
  apply Prod.ext
  · change b.1 = a.1 - (b.2 - a.2)
    rw [← eq_sub_iff_add_eq] at h
    rw [h]
    abel
  · change b.2 = a.2 + (b.2 - a.2)
    abel

/-- Reversing an edge negates the logarithmic contribution. -/
theorem logEdgeCost_reverse (a b : V × V) (h : b.1 + b.2 = a.1 + a.2) :
    logEdgeCost (R := R) b a = -logEdgeCost a b := by
  let t := b.2 - a.2
  have hb : b = (a.1 - t, a.2 + t) := pair_eq_shift h
  have ha : a = (b.1 - (-t), b.2 + (-t)) := by
    have h' : a.2 - b.2 = -t := by dsimp [t]; abel
    exact (pair_eq_shift h.symm).trans (by simp only [h'])
  calc
    _ = (b.2 - b.1 + -t) ⊗ₜ[R] (-t) := by rw [ha, logEdgeCost_shift]
    _ = -((a.2 - a.1 + t) ⊗ₜ[R] t) := by
      have he : b.2 - b.1 + -t = a.2 - a.1 + t := by rw [hb]; dsimp only; abel
      rw [he, TensorProduct.tmul_neg]
    _ = _ := by rw [hb, logEdgeCost_shift]

/-- A reflection contributes its reflection amount paired with the increase of the second pivot. -/
theorem logEdgeCost_reflect (a : V × V) (u : V) :
    logEdgeCost (R := R) a (pivotReflect u a) = u ⊗ₜ[R] (a.1 + u - a.2) := by
  have he : pivotReflect u a = (a.1 - (a.1 + u - a.2), a.2 + (a.1 + u - a.2)) := by
    apply Prod.ext <;> dsimp [pivotReflect] <;> abel
  rw [he, logEdgeCost_shift, show a.2 - a.1 + (a.1 + u - a.2) = u by abel]

/-- For three successive reflection amounts the difference of the two square costs
is the alternating tensor of their differences. -/
theorem logEdgeCost_reflection_square (a : V × V) (u v w : V) :
    logEdgeCost (R := R) a (pivotReflect u a) +
      logEdgeCost (pivotReflect u a) (pivotReflect w (pivotReflect v a)) -
      (logEdgeCost a (pivotReflect v a) +
          logEdgeCost (pivotReflect v a) (pivotReflect w (pivotReflect v a))) =
    (u - v) ⊗ₜ[R] (w - v) - (w - v) ⊗ₜ[R] (u - v) := by
  have he : pivotReflect w (pivotReflect v a) = pivotReflect (u + w - v) (pivotReflect u a) := by
    apply Prod.ext <;> dsimp [pivotReflect] <;> abel
  have hb : logEdgeCost (R := R) (pivotReflect u a) (pivotReflect w (pivotReflect v a)) =
      (u + w - v) ⊗ₜ[R] ((pivotReflect u a).1 + (u + w - v) - (pivotReflect u a).2) := by
    rw [he, logEdgeCost_reflect]
  rw [hb, logEdgeCost_reflect, logEdgeCost_reflect, logEdgeCost_reflect]
  simp only [pivotReflect, TensorProduct.tmul_sub, TensorProduct.tmul_add,
    TensorProduct.sub_tmul, TensorProduct.add_tmul]
  abel

end Counting.FullDifferential
