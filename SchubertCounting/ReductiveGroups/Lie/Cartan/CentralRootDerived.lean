import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Solvable

/-!
# Central Root Derived

Nonzero root spaces of a Lie algebra lie in its derived ideal. -/

noncomputable section
namespace ReductiveGroups
open LieAlgebra LieModule

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L) [LieRing.IsNilpotent H]

/-- A weight occurring in the adjoint representation is zero on every
central element of the acting subalgebra. -/
theorem rootWeight_apply_eq_zero_of_mem_center
    (α : Weight K H L) (h : H) (hh : (h : L) ∈ center K L) :
    α h = 0 := by
  obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
  have hz : (toEnd K H L) h = 0 := by
    ext y
    have hc : ⁅y, (h : L)⁆ = 0 :=
      (mem_maxTrivSubmodule K L L (h : L)).mp hh y
    change ⁅(h : L), y⁆ = 0
    calc
      ⁅(h : L), y⁆ = -⁅y, (h : L)⁆ := (lie_skew (h : L) y).symm
      _ = 0 := by rw [hc, neg_zero]
  obtain ⟨k, hk⟩ := (mem_genWeightSpace L (α : H → K) x).mp hx h
  rw [hz] at hk
  have hscalar : (-α h) ^ k • x = 0 := by
    rw [zero_sub, ← neg_smul, smul_pow, one_pow] at hk
    simpa using hk
  by_contra ha
  have hp : (-α h) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr ha)
  exact hx0 ((smul_eq_zero.mp hscalar).resolve_left hp)

end ReductiveGroups
