module

public import SchubertCounting.Paper.CountingGaussTransferRigidity
public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.FunProp
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Real priorities and the open Monge inequalities

The strict Monge condition is open on real lower-position values. Evaluation
at a small positive transcendental number gives an injective rational-linear
map from the lexicographic coordinates to the reals.
-/

@[expose] public section

namespace Counting

open Set Polynomial

/-- Strict Monge real values form an open set. -/
theorem isOpen_strictMongeValue_real {n : ℕ} :
    IsOpen {w : LowerPos n → ℝ | IsStrictMongeValue w} := by
  have hEq : {w : LowerPos n → ℝ | IsStrictMongeValue w} =
      ⋂ i : Fin n, ⋂ k : Fin n, ⋂ j : Fin n, ⋂ l : Fin n,
        ⋂ hjl : j < l, ⋂ hli : l ≤ i, ⋂ hik : i < k,
        {w | w (LowerPos.mk i j (hjl.le.trans hli)) + w (LowerPos.mk k l (hli.trans hik.le)) <
          w (LowerPos.mk i l hli) + w (LowerPos.mk k j (hjl.le.trans (hli.trans hik.le)))} := by
    ext w
    simp [IsStrictMongeValue]
  rw [hEq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun l =>
    isOpen_iInter_of_finite fun hjl => isOpen_iInter_of_finite fun hli =>
    isOpen_iInter_of_finite fun hik => isOpen_lt ?_ ?_
  all_goals fun_prop

/-- There are positive real transcendental numbers below any positive bound. -/
theorem exists_transcendental_real_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ Transcendental ℚ δ := by
  have hDense := (Algebraic.countable ℚ ℝ).dense_compl ℝ
  obtain ⟨δ, ht, hb⟩ := hDense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hε)
  exact ⟨δ, hb.1, hb.2, ht⟩

/-- A rational weight vector as the coefficient vector of a polynomial. -/
noncomputable def priorityPolynomial (b : ℕ) : (Fin b → ℚ) →ₗ[ℚ] ℚ[X] :=
  (degreeLT ℚ b).subtype.comp (degreeLTEquiv ℚ b).symm.toLinearMap

/-- The coefficient at a coordinate agrees with the weight at that coordinate. -/
theorem coeff_priorityPolynomial {b : ℕ} (v : Fin b → ℚ) (i : Fin b) :
    (priorityPolynomial b v).coeff i = v i :=
  congrFun ((degreeLTEquiv ℚ b).apply_symm_apply v) i

/-- Evaluation of the weight polynomial at a real priority. -/
noncomputable def realPriority (δ : ℝ) (b : ℕ) : (Fin b → ℚ) →ₗ[ℚ] ℝ :=
  (aeval δ).toLinearMap.comp (priorityPolynomial b)

/-- A transcendental priority preserves rational linear independence. -/
theorem realPriority_injective {δ : ℝ} (hδ : Transcendental ℚ δ) (b : ℕ) :
    Function.Injective (realPriority δ b) := by
  intro u v huv
  apply sub_eq_zero.mp
  have hpol : priorityPolynomial b (u - v) = 0 := by
    by_contra hn
    refine hδ ⟨priorityPolynomial b (u - v), hn, ?_⟩
    change realPriority δ b (u - v) = 0
    rw [map_sub, huv, sub_self]
  funext i
  rw [← coeff_priorityPolynomial (u - v) i, hpol, coeff_zero, Pi.zero_apply]

end Counting
