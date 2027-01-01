module

public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The complete normed field of a real additive valuation

The exponential of the negative value gives an ultrametric absolute value.
The usual field completion carries the same norm on constants, and the
ultrametric inequality extends by density.
-/

@[expose] public section

namespace Counting.RealHensel

open UniformSpace

variable {K : Type*} [Field K] (ν : AddValuation K (WithTop ℝ))

open Classical in
/-- The absolute value attached to a real additive valuation. -/
noncomputable def valueNorm (x : K) : ℝ :=
  if x = 0 then 0 else Real.exp (-val0 ν x)

/-- The value norm of zero is zero. -/
@[simp] theorem valueNorm_zero : valueNorm ν 0 = 0 := by simp [valueNorm]

/-- The value norm of a nonzero element is the exponential of its negative value. -/
theorem valueNorm_ne_zero {x : K} (hx : x ≠ 0) : valueNorm ν x = Real.exp (-val0 ν x) := by
  simp [valueNorm, hx]

/-- The value norm is nonnegative. -/
theorem valueNorm_nonneg (x : K) : 0 ≤ valueNorm ν x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [valueNorm_ne_zero ν hx]
    exact (Real.exp_pos _).le

/-- The value norm vanishes exactly at zero. -/
theorem valueNorm_eq_zero (x : K) : valueNorm ν x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [valueNorm_ne_zero ν hx, hx, Real.exp_ne_zero]

/-- The value norm is multiplicative. -/
theorem valueNorm_mul (x y : K) : valueNorm ν (x * y) = valueNorm ν x * valueNorm ν y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [valueNorm_ne_zero ν (mul_ne_zero hx hy), valueNorm_ne_zero ν hx, valueNorm_ne_zero ν hy,
    val0_mul ν hx hy, neg_add, Real.exp_add]

/-- The exponential reverses the additive valuation inequality. -/
theorem valueNorm_add_le_max (x y : K) :
    valueNorm ν (x + y) ≤ max (valueNorm ν x) (valueNorm ν y) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_add]
    exact le_max_right _ _
  by_cases hy : y = 0
  · subst y
    rw [add_zero]
    exact le_max_left _ _
  by_cases hs : x + y = 0
  · rw [hs, valueNorm_zero]
    exact (valueNorm_nonneg ν x).trans (le_max_left _ _)
  have hν := ν.map_add x y
  rw [← coe_val0 ν hx, ← coe_val0 ν hy, ← coe_val0 ν hs] at hν
  rw [valueNorm_ne_zero ν hx, valueNorm_ne_zero ν hy, valueNorm_ne_zero ν hs]
  rcases le_total (val0 ν x) (val0 ν y) with h | h
  · rw [min_eq_left (WithTop.coe_le_coe.mpr h)] at hν
    exact (Real.exp_le_exp.mpr (neg_le_neg (WithTop.coe_le_coe.mp hν))).trans (le_max_left _ _)
  · rw [min_eq_right (WithTop.coe_le_coe.mpr h)] at hν
    exact (Real.exp_le_exp.mpr (neg_le_neg (WithTop.coe_le_coe.mp hν))).trans (le_max_right _ _)

/-- The real absolute value determined by the additive valuation. -/
noncomputable def valueAbsolute : AbsoluteValue K ℝ where
  toFun := valueNorm ν
  map_mul' := valueNorm_mul ν
  nonneg' := valueNorm_nonneg ν
  eq_zero' := valueNorm_eq_zero ν
  add_le' x y := (valueNorm_add_le_max ν x y).trans
    (max_le_add_of_nonneg (valueNorm_nonneg ν x) (valueNorm_nonneg ν y))

/-- A normed-field structure using the valuation norm. -/
@[instance_reducible]
noncomputable def valueNormedField : NormedField K := (valueAbsolute ν).toNormedField

/-- The norm on the valued field is ultrametric. -/
theorem valueNormedField_isUltrametric :
    letI := valueNormedField ν
    IsUltrametricDist K := by
  let _ := valueNormedField ν
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (valueNorm_add_le_max ν)

/-- The completion of an ultrametric normed field is ultrametric. -/
theorem completion_isUltrametric {E : Type*} [NormedField E] [IsUltrametricDist E] :
    IsUltrametricDist (Completion E) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_le <;> fun_prop
  | ih a b =>
    simpa only [← Completion.coe_add, Completion.norm_coe] using
      IsUltrametricDist.norm_add_le_max a b

/-- The completed field has the same valuation norm on embedded constants. -/
theorem norm_completion_coe (x : K) :
    letI := valueNormedField ν
    ‖(x : Completion K)‖ = valueNorm ν x := by
  let _ := valueNormedField ν
  exact Completion.norm_coe x

/-- Integral values have norm at most one, including the zero element. -/
theorem valueNorm_le_one_iff (x : K) : valueNorm ν x ≤ 1 ↔ 0 ≤ ν x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [valueNorm_ne_zero ν hx, ← Real.exp_zero, Real.exp_le_exp, ← coe_val0 ν hx,
    ← WithTop.coe_zero, WithTop.coe_le_coe]
  constructor <;> intro h <;> linarith

/-- Strictly positive values have norm strictly less than one. -/
theorem valueNorm_lt_one_iff (x : K) : valueNorm ν x < 1 ↔ 0 < ν x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [valueNorm_ne_zero ν hx, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero, ← coe_val0 ν hx,
    ← WithTop.coe_zero, WithTop.coe_lt_coe]

/-- Value zero is equivalent to unit norm. -/
theorem valueNorm_eq_one_iff (x : K) : valueNorm ν x = 1 ↔ ν x = 0 := by
  have hLower : 1 ≤ valueNorm ν x ↔ ν x ≤ 0 := by
    rw [← not_lt, valueNorm_lt_one_iff, not_lt]
  rw [le_antisymm_iff, valueNorm_le_one_iff, hLower, and_comm, ← le_antisymm_iff]

end Counting.RealHensel
