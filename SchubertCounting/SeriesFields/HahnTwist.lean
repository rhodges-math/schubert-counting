module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Algebra.Order.Ring.Rat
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
public import Batteries.Data.List.Pairwise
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
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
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
# Coefficientwise operators on Hahn series

For a family of additive maps `φ q : K → K` indexed by the exponents, applying `φ q` to the
coefficient of `t^q` defines an operator on `HahnSeries ℚ K` whose support only shrinks. When
`φ (i + j) (a * b) = φ i a * b + a * φ j b`, the operator satisfies the Leibniz rule. Two cases
give the Euler derivations of the iterated Puiseux fields: `φ q c = q c` (the outer variable,
`t ∂/∂t`) and `φ q c = D c` for a derivation `D` of the coefficients (an inner variable).
-/

@[expose] public section

namespace SeriesFields

open HahnSeries

variable {K : Type*} [Field K]

/-- The operator applying `φ q` to the coefficient of `t^q`. -/
def twist (φ : ℚ → K →+ K) (x : HahnSeries ℚ K) : HahnSeries ℚ K where
  coeff q := φ q (x.coeff q)
  isPWO_support' := x.isPWO_support.mono fun q hq =>
    (mem_support _ _).2 fun h => hq (by simp only [h, map_zero])

variable (φ : ℚ → K →+ K)

/-- The coefficient of `t^q` of the twisted series is `φ q` of the coefficient. -/
@[simp]
theorem coeff_twist (x : HahnSeries ℚ K) (q : ℚ) : (twist φ x).coeff q = φ q (x.coeff q) := rfl

/-- Twisting does not enlarge the support. -/
theorem support_twist_subset (x : HahnSeries ℚ K) : (twist φ x).support ⊆ x.support := by
  intro q hq
  rw [mem_support] at hq ⊢
  intro h; apply hq; rw [coeff_twist, h, map_zero]

/-- Twisting is additive. -/
theorem twist_add (x y : HahnSeries ℚ K) : twist φ (x + y) = twist φ x + twist φ y := by
  ext q; simp

/-- Twisting a monomial `c t^q` gives `(φ q c) t^q`. -/
theorem twist_single (q : ℚ) (c : K) : twist φ (single q c) = single q (φ q c) := by
  ext r
  by_cases h : r = q
  · subst h; simp
  · simp [coeff_single_of_ne h]

/-- **Leibniz rule** for coefficientwise operators. -/
theorem twist_mul (hφ : ∀ i j a b, φ (i + j) (a * b) = φ i a * b + a * φ j b)
    (x y : HahnSeries ℚ K) : twist φ (x * y) = twist φ x * y + x * twist φ y := by
  ext a
  rw [coeff_twist, coeff_mul, map_sum, coeff_add,
    coeff_mul_left' x.isPWO_support (support_twist_subset φ x),
    coeff_mul_right' y.isPWO_support (support_twist_subset φ y), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_twist, coeff_twist, ← hφ, hij.2.2]

end SeriesFields
