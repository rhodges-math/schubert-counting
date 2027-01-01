module

public import Mathlib.Tactic.Module
public import SchubertCounting.Paper.CountingSpanValue
public import SchubertCounting.Paper.CountingSpanChartTensor

/-! # The local tensor identity for compatible row and column exchanges -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V]

/-- The reflected update of the two affected pivot values. -/
def pivotReflect (u : V) (a : V × V) : V × V :=
  (a.2 - u, a.1 + u)

/-- Reflecting by the same increment twice restores the pivots. -/
theorem pivotReflect_involutive (u : V) : Function.Involutive (pivotReflect u) := by
  rintro ⟨a, b⟩
  simp [pivotReflect]

variable [Module ℚ V]

/-- The tensor contribution of an oriented edge for the two affected pivots. -/
noncomputable def pivotEdgeCost (a b : V × V) : V ⊗[ℚ] V :=
  (1 / 2 : ℚ) • ((a.1 + b.1) ⊗ₜ[ℚ] (b.1 - a.1) + (a.2 + b.2) ⊗ₜ[ℚ] (b.2 - a.2))

/-- The edge cost from a pair to itself is zero. -/
@[simp]
theorem pivotEdgeCost_self (a : V × V) : pivotEdgeCost a a = 0 := by
  simp [pivotEdgeCost]

/-- The edge tensor is negated when the edge is traversed in the opposite direction. -/
theorem pivotEdgeCost_reverse (a b : V × V) : pivotEdgeCost b a = -pivotEdgeCost a b := by
  simp only [pivotEdgeCost, TensorProduct.tmul_sub, TensorProduct.add_tmul, smul_add, smul_sub]
  abel

/-- In a reflection the first tensor factor is the reflection value and the second is the
increase of the second pivot. -/
theorem pivotEdgeCost_reflect (u : V) (a : V × V) :
    pivotEdgeCost a (pivotReflect u a) = u ⊗ₜ[ℚ] (a.1 + u - a.2) := by
  simp only [pivotEdgeCost, pivotReflect, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.add_tmul, TensorProduct.sub_tmul, smul_add, smul_sub]
  module

/-- Reflecting both endpoints adds the pairing with the change of their coordinate difference. -/
theorem pivotEdgeCost_reflect_both (u : V) (a b : V × V) :
    pivotEdgeCost (pivotReflect u a) (pivotReflect u b) =
      pivotEdgeCost a b + u ⊗ₜ[ℚ] ((b.1 - a.1) - (b.2 - a.2)) := by
  simp only [pivotEdgeCost, pivotReflect, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.add_tmul, TensorProduct.sub_tmul, smul_add, smul_sub]
  module

/-- The edge tensors agree along both routes across a compatible exchange square. -/
theorem pivotSquare_cost (a b a' b' : V × V)
    (h : (a = b ∧ a' = b') ∨ (∃ u, b = pivotReflect u a ∧ b' = pivotReflect u a') ∨
      b = a' ∨ a = b') :
    pivotEdgeCost a b + pivotEdgeCost b b' =
      pivotEdgeCost a a' + pivotEdgeCost a' b' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | rfl | rfl
  · simp
  · rw [pivotEdgeCost_reflect, pivotEdgeCost_reflect_both, pivotEdgeCost_reflect]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub]
    abel
  · rfl
  · rw [pivotEdgeCost_reverse a b, pivotEdgeCost_reverse a a']
    simp

variable {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

omit [Module ℚ V] in
/-- A zero exchange coefficient leaves the pivots unchanged. A nonzero coefficient gives
a reflection with its finite value. -/
noncomputable def valuedPivotReflect (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (t : K) (a : V × V) : V × V := by
  classical
  exact if t = 0 then a else pivotReflect (ψ (val0 ν t)) a

omit [Module ℚ V] in
/-- In the omission case the horizontal exchange coefficients are `z` and `z + q`.
The valuation comparison produces a common reflection or equal opposite vertices. -/
theorem valuedPivotSquare_compatible (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (z : K) {q : K} (hq : q ≠ 0) (a : V × V) :
    let a' := valuedPivotReflect ν ψ q a
    let b := valuedPivotReflect ν ψ z a
    let b' := valuedPivotReflect ν ψ (z + q) a'
    (∃ u, b = pivotReflect u a ∧ b' = pivotReflect u a') ∨ b = a' ∨ a = b' := by
  classical
  intro a' b b'
  by_cases hz : z = 0
  · right
    right
    simp [a', b', hz, hq, valuedPivotReflect]
    exact (pivotReflect_involutive _ a).symm
  rcases lt_trichotomy (ν z) (ν q) with h | h | h
  · left
    have hv := ν.map_add_eq_of_lt_left h
    have hn : z + q ≠ 0 := ν.ne_top_iff.mp (hv.trans_ne (ν.ne_top_iff.mpr hz))
    exact ⟨ψ (val0 ν z), by simp [b, valuedPivotReflect, hz],
      by simp [b', valuedPivotReflect, hn, val0, hv]⟩
  · right
    left
    simp [a', b, valuedPivotReflect, hz, hq, val0, h]
  · right
    right
    have hv := ν.map_add_eq_of_lt_right h
    have hn : z + q ≠ 0 := ν.ne_top_iff.mp (hv.trans_ne (ν.ne_top_iff.mpr hq))
    simp [a', b', valuedPivotReflect, hn, hq, val0, hv]
    exact (pivotReflect_involutive _ a).symm

/-- The local square contribution when the column exchange is an omission and the two
exchanges affect the same pair of pivots. -/
theorem valuedPivotSquare_cost (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (z : K) {q : K} (hq : q ≠ 0) (a : V × V) :
    let a' := valuedPivotReflect ν ψ q a
    let b := valuedPivotReflect ν ψ z a
    let b' := valuedPivotReflect ν ψ (z + q) a'
    pivotEdgeCost a b + pivotEdgeCost b b' =
      pivotEdgeCost a a' + pivotEdgeCost a' b' :=
  pivotSquare_cost _ _ _ _ (Or.inr (valuedPivotSquare_compatible ν ψ z hq a))

end Counting
