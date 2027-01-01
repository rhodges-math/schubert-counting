module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Aesop.Constants
public import Aesop.Exception
public import Aesop.Forward.State.ApplyGoalDiff
public import Aesop.Forward.State.Initial
public import Aesop.Script.OptimizeSyntax
public import Aesop.Script.StructureDynamic
public import Aesop.Script.StructureStatic
public import Aesop.Script.UScriptToSScript
public import Aesop.Script.Util
public import Aesop.Search.Expansion.Basic
public import Aesop.Search.Expansion.Simp
public import Aesop.Search.Queue
public import Aesop.Tree.Free
public import Aesop.Tree.Stats
public import Aesop.Util.EqualUpToIds
public import Aesop.Util.Tactic
public import Aesop.Util.Tactic.Unfold
public import Aesop.Util.UnionFind
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Lean.Compiler.IR.CompilerM
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Term
public import Lean.ExtraModUses
public import Lean.Meta.CollectMVars
public import Lean.Meta.CompletionName
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Integral power series over a valued field

The setting of §4 for Taylor coefficients. `K` is a field with an additive valuation
`v : AddValuation K Γ₀`. A formal power series in commuting indeterminates `σ` over `K` is
*integral* when all its Taylor coefficients have nonnegative value, and it *reduces to zero*
when all its coefficients have positive value. Two integral series have the same reduction when
their difference reduces to zero.

* `intSeries v σ`: the subring of integral series.
* `IsPosSeries v f`: `f` reduces to zero; stable under sums and under products with integral
  series.
* `isPosSeries_C`, `C_mem_intSeries`: constants.
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable (v : AddValuation K Γ₀) (σ : Type*)

/-- The subring of power series in the variables `σ` over `K` whose Taylor coefficients are all
integral (have nonnegative value). -/
def intSeries : Subring (MvPowerSeries σ K) where
  carrier := {f | ∀ n, 0 ≤ v (coeff n f)}
  mul_mem' {f g} hf hg n := by
    classical
    rw [coeff_mul]
    refine AddValuation.map_le_sum v fun x _ => ?_
    rw [AddValuation.map_mul]
    exact add_nonneg (hf _) (hg _)
  one_mem' n := by
    classical
    rw [coeff_one]
    split_ifs
    · rw [AddValuation.map_one]
    · rw [AddValuation.map_zero]; exact le_top
  add_mem' {f g} hf hg n := by
    rw [map_add]
    exact AddValuation.map_le_add v (hf n) (hg n)
  zero_mem' n := by rw [map_zero, AddValuation.map_zero]; exact le_top
  neg_mem' {f} hf n := by rw [map_neg, AddValuation.map_neg]; exact hf n

variable {v σ}

/-- Membership in the integral series: every Taylor coefficient has nonnegative value. -/
theorem mem_intSeries {f : MvPowerSeries σ K} :
    f ∈ intSeries v σ ↔ ∀ n, 0 ≤ v (coeff n f) := Iff.rfl

/-- A constant series is integral when the constant is. -/
theorem C_mem_intSeries {c : K} (hc : 0 ≤ v c) : C c ∈ intSeries v σ := by
  classical
  intro n
  rw [coeff_C]
  split_ifs
  · exact hc
  · rw [AddValuation.map_zero]; exact le_top

variable (v) in
/-- A power series *reduces to zero*: all its Taylor coefficients have positive value. -/
def IsPosSeries (f : MvPowerSeries σ K) : Prop := ∀ n, 0 < v (coeff n f)

/-- A series reducing to zero is integral. -/
theorem IsPosSeries.mem {f : MvPowerSeries σ K} (hf : IsPosSeries v f) :
    f ∈ intSeries v σ :=
  fun n => (hf n).le

/-- The zero series reduces to zero. -/
theorem isPosSeries_zero : IsPosSeries v (0 : MvPowerSeries σ K) := fun n => by
  rw [map_zero, AddValuation.map_zero]; exact LinearOrderedAddCommGroupWithTop.top_pos

/-- Series reducing to zero are closed under addition. -/
theorem IsPosSeries.add {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : IsPosSeries v g) : IsPosSeries v (f + g) := fun n => by
  rw [map_add]; exact AddValuation.map_lt_add v (hf n) (hg n)

/-- Series reducing to zero are closed under negation. -/
theorem IsPosSeries.neg {f : MvPowerSeries σ K} (hf : IsPosSeries v f) :
    IsPosSeries v (-f) := fun n => by rw [map_neg, AddValuation.map_neg]; exact hf n

/-- Series reducing to zero are closed under subtraction. -/
theorem IsPosSeries.sub {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : IsPosSeries v g) : IsPosSeries v (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- A finite sum of series reducing to zero reduces to zero. -/
theorem isPosSeries_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ K}
    (hf : ∀ i ∈ s, IsPosSeries v (f i)) : IsPosSeries v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isPosSeries_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A series reducing to zero times an integral series reduces to zero. -/
theorem IsPosSeries.mul_right {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : g ∈ intSeries v σ) : IsPosSeries v (f * g) := fun n => by
  classical
  rw [coeff_mul]
  refine AddValuation.map_lt_sum v LinearOrderedAddCommGroupWithTop.zero_ne_top fun x _ => ?_
  rw [AddValuation.map_mul]
  exact lt_of_lt_of_le (hf _) (le_add_of_nonneg_right (hg _))

/-- An integral series times a series reducing to zero reduces to zero. -/
theorem IsPosSeries.mul_left {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : g ∈ intSeries v σ) : IsPosSeries v (g * f) := by
  rw [mul_comm]; exact hf.mul_right hg

/-- A constant of positive value reduces to zero. -/
theorem isPosSeries_C {c : K} (hc : 0 < v c) : IsPosSeries v (C c : MvPowerSeries σ K) := by
  classical
  intro n
  rw [coeff_C]
  split_ifs
  · exact hc
  · rw [AddValuation.map_zero]; exact LinearOrderedAddCommGroupWithTop.top_pos

/-- Two integral series whose differences from a third reduce to zero have difference reducing
to zero. -/
theorem IsPosSeries.trans {f g k : MvPowerSeries σ K} (h₁ : IsPosSeries v (f - g))
    (h₂ : IsPosSeries v (g - k)) : IsPosSeries v (f - k) := by
  have := h₁.add h₂
  rwa [sub_add_sub_cancel] at this

end Counting
