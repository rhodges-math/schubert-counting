module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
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
public import Batteries.Data.List.Count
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
public import Init.Data.Repr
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-! # Simple zeros of real or complex polynomial systems

The Jacobian has equations as rows and variables as columns. Its entries are evaluations
of the formal partial derivatives, and it induces the strict derivative of evaluation.
-/

@[expose] public section

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {σ : Type*} [Fintype σ]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Evaluate every equation of a polynomial system at the same point. -/
noncomputable def systemEval (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) : σ → 𝕜 :=
  fun i => aeval x (f i)

/-- The evaluated formal Jacobian, with equations as rows and variables as columns. -/
noncomputable def systemJacobian (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) : Matrix σ σ 𝕜 :=
  Matrix.of fun i j => aeval x (pderiv j (f i))

/-- A simple zero satisfies every equation and has a nonsingular formal Jacobian. -/
def IsSimpleRoot (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) : Prop :=
  (∀ i, aeval x (f i) = 0) ∧ (systemJacobian f x).det ≠ 0

/-- The derivative of one evaluated polynomial as the sum of its coordinate partials. -/
noncomputable def evalDerivative (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    (σ → 𝕜) →L[𝕜] 𝕜 :=
  ∑ j, aeval x (pderiv j p) • ContinuousLinearMap.proj j

/-- Applying the polynomial derivative is the coordinate pairing with its formal partials. -/
theorem evalDerivative_apply (p : MvPolynomial σ 𝕜) (x v : σ → 𝕜) :
    evalDerivative p x v = ∑ j, aeval x (pderiv j p) * v j := by
  simp [evalDerivative]

private theorem evalDerivative_add (p q : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    evalDerivative (p + q) x = evalDerivative p x + evalDerivative q x := by
  ext v
  simp [evalDerivative_apply, add_mul, Finset.sum_add_distrib]

private theorem evalDerivative_mul_X (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) (i : σ) :
    evalDerivative (p * X i) x =
      aeval x p • ContinuousLinearMap.proj i + x i • evalDerivative p x := by
  ext v
  simp [evalDerivative_apply, Pi.single_apply, apply_ite,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

/-- Formal partial derivatives give the strict derivative of polynomial evaluation. -/
theorem aeval_hasStrictFDerivAt (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasStrictFDerivAt (fun y => aeval y p) (evalDerivative p x) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hzero : evalDerivative (C c) x = 0 := by
      ext v
      simp [evalDerivative_apply]
    rw [hzero]
    simpa using (hasStrictFDerivAt_const (𝕜 := 𝕜) c x)
  | add p q hp hq =>
    simpa only [map_add, evalDerivative_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, aeval_X, evalDerivative_mul_X] using
      hp.fun_mul (hasStrictFDerivAt_apply i x)

/-- The formal Jacobian induces the strict derivative of the polynomial system. -/
theorem system_hasStrictFDerivAt (f : σ → MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasStrictFDerivAt (systemEval f)
      (Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap x := by
  apply hasStrictFDerivAt_pi'.mpr
  intro i
  have hderivative : (ContinuousLinearMap.proj i).comp
      (Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap = evalDerivative (f i) x := by
    ext v
    change (∑ j, systemJacobian f x i j * v j) = evalDerivative (f i) x v
    rw [evalDerivative_apply]
    rfl
  change HasStrictFDerivAt (fun y => aeval y (f i)) _ x
  rw [hderivative]
  exact aeval_hasStrictFDerivAt (f i) x

/-- The Jacobian at a simple root gives a continuous linear equivalence. -/
noncomputable def IsSimpleRoot.derivativeEquiv {f : σ → MvPolynomial σ 𝕜} {x : σ → 𝕜}
    (hx : IsSimpleRoot f x) : (σ → 𝕜) ≃L[𝕜] (σ → 𝕜) :=
  (Matrix.toLinearEquiv (Pi.basisFun 𝕜 σ) (systemJacobian f x)
    (isUnit_iff_ne_zero.mpr hx.2)).toContinuousLinearEquiv

end PolynomialSystems
