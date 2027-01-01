module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.WithTopology

/-!
# Rational radial functions and their derivatives

The radial functions `(1-r^2)/(1+r^2)` and `2r/(1+r^2)` have rational first and second
derivatives. Over the reals their denominators are positive, and the rational formulas compute
the derivatives at every rational argument without approximation.
-/

@[expose] public section

namespace RationalRotations

/-- The diagonal radial function `(1-r^2)/(1+r^2)`. -/
def radialA {K : Type*} [Field K] (r : K) : K := (1 - r ^ 2) / (1 + r ^ 2)

/-- The off-diagonal radial function `2r/(1+r^2)`. -/
def radialU {K : Type*} [Field K] (r : K) : K := 2 * r / (1 + r ^ 2)

/-- The rational first-derivative formula for the diagonal radial function. -/
def radialADeriv {K : Type*} [Field K] (r : K) : K := -4 * r / (1 + r ^ 2) ^ 2

/-- The rational first-derivative formula for the off-diagonal radial function. -/
def radialUDeriv {K : Type*} [Field K] (r : K) : K := 2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2

/-- The rational second-derivative formula for the diagonal radial function. -/
def radialASecond {K : Type*} [Field K] (r : K) : K :=
  4 * (3 * r ^ 2 - 1) / (1 + r ^ 2) ^ 3

/-- The rational second-derivative formula for the off-diagonal radial function. -/
def radialUSecond {K : Type*} [Field K] (r : K) : K :=
  4 * r * (r ^ 2 - 3) / (1 + r ^ 2) ^ 3

/-- The radial denominator is positive at every real argument. -/
theorem radial_denominator_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

/-- Twice the radial argument's absolute value is bounded by its quadratic denominator. -/
theorem two_abs_le_denominator (r : ℝ) : 2 * |r| ≤ 1 + r ^ 2 := by
  nlinarith [sq_nonneg (|r| - 1), sq_abs r]

/-- The numerator of the diagonal radial function is bounded by its denominator. -/
theorem radial_numerator_abs_le (r : ℝ) : |1 - r ^ 2| ≤ 1 + r ^ 2 := by
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

/-- The quadratic radial denominator is at most its square. -/
theorem radial_denominator_le_sq (r : ℝ) : 1 + r ^ 2 ≤ (1 + r ^ 2) ^ 2 := by
  have h := pow_le_pow_right₀ (by nlinarith [sq_nonneg r] : (1 : ℝ) ≤ 1 + r ^ 2)
    (by decide : 1 ≤ 2)
  simpa only [pow_one] using h

/-- The square of the radial denominator is at most its cube. -/
theorem radial_denominator_sq_le_cube (r : ℝ) : (1 + r ^ 2) ^ 2 ≤ (1 + r ^ 2) ^ 3 :=
  pow_le_pow_right₀ (by nlinarith [sq_nonneg r]) (by decide)

end RationalRotations
