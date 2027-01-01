module

public import SchubertCounting.SeriesFields.Taylor
public import Mathlib.Analysis.Normed.Field.Ultra
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Taylor estimates in the nonarchimedean unit ball

Norm bounds define ideals in the unit-ball subring. Applying the algebraic
Taylor congruences in these ideals gives an error bound that is linear in
the increment, with a factor equal to the radius around the fixed center.
-/

@[expose] public section

namespace Counting.RealHensel

open MvPolynomial

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- The subring of elements of norm at most one. -/
def integers : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  neg_mem' := by
    intro a ha
    change ‖-a‖ ≤ 1
    exact (norm_neg a).trans_le ha
  mul_mem' := by
    intro a b ha hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul ha hb (norm_nonneg _) zero_le_one

/-- A closed norm ball about zero inside the unit-ball subring. -/
def ballIdeal (r : ℝ) (hr : 0 ≤ r) : Ideal (integers K) where
  carrier := {x | ‖(x : K)‖ ≤ r}
  zero_mem' := by
    change ‖(0 : K)‖ ≤ r
    rw [norm_zero]
    exact hr
  add_mem' := by
    intro a b ha hb
    exact (IsUltrametricDist.norm_add_le_max (a : K) b).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change ‖(a : K) * (b : K)‖ ≤ r
    rw [norm_mul, ← one_mul r]
    exact mul_le_mul a.property hb (norm_nonneg _) zero_le_one

variable {K} {σ : Type*} [Fintype σ]

/-- The product of two norm-ball ideals is bounded by the product of their radii. -/
theorem ballIdeal_mul_le (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ballIdeal K r hr * ballIdeal K s hs ≤ ballIdeal K (r * s) (mul_nonneg hr hs) := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change ‖(a : K) * (b : K)‖ ≤ r * s
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) hr

/-- The first-order error measured against the derivative at a fixed center
has norm at most the radius times the size of the increment. -/
theorem norm_taylor_error_le (P : MvPolynomial σ (integers K))
    (x y z : σ → integers K) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    (hy : ∀ i, ‖((y i - z i : integers K) : K)‖ ≤ r)
    (hxy : ∀ i, ‖((x i - y i : integers K) : K)‖ ≤ ρ) :
    ‖((eval x P - eval y P - ∑ i, eval z (pderiv i P) * (x i - y i) : integers K) : K)‖ ≤ r *
        ρ := by
  classical
  let I := ballIdeal K ρ hρ
  let J := ballIdeal K (r * ρ) (mul_nonneg hr hρ)
  let δ := x - y
  have hx : y + δ = x := by dsimp [δ]; abel
  have hz : z + (y - z) = y := by abel
  have hδ : ∀ i, δ i ∈ I := hxy
  have hpow : I ^ 2 ≤ J := by
    rw [pow_two]
    refine (ballIdeal_mul_le (K := K) ρ ρ hρ hρ).trans ?_
    intro a ha
    exact (show ‖(a : K)‖ ≤ ρ * ρ from ha).trans (mul_le_mul_of_nonneg_right hρr hρ)
  have hrem := SeriesFields.eval_add_sub_sub_mem I P y δ hδ
  rw [hx] at hrem
  have hDeriv (i : σ) : ‖((eval y (pderiv i P) - eval z (pderiv i P) : integers K) : K)‖ ≤ r := by
    have h := SeriesFields.eval_add_sub_mem (ballIdeal K r hr) (pderiv i P) z (y - z) hy
    rwa [hz] at h
  have hSum : (∑ i, (eval y (pderiv i P) - eval z (pderiv i P)) * δ i) ∈ J := by
    apply J.sum_mem
    intro i _
    change ‖((eval y (pderiv i P) - eval z (pderiv i P) : integers K) : K) * (δ i : K)‖ ≤ r * ρ
    rw [norm_mul]
    exact mul_le_mul (hDeriv i) (hxy i) (norm_nonneg _) hr
  have he : eval x P - eval y P - ∑ i, eval z (pderiv i P) * δ i =
      (eval x P - eval y P - ∑ i, eval y (pderiv i P) * δ i) +
        ∑ i, (eval y (pderiv i P) - eval z (pderiv i P)) * δ i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  change eval x P - eval y P - ∑ i, eval z (pderiv i P) * δ i ∈ J
  rw [he]
  exact J.add_mem (hpow hrem) hSum

end Counting.RealHensel
