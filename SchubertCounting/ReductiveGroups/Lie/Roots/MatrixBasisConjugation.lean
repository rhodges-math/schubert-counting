module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Matrix Basis Conjugation

Change of basis as conjugation by an invertible matrix. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open Module

variable {K : Type*} [Field K] (n : ℕ)

/-- Every basis change on `Fin n → K` is conjugation by a GL matrix.
The formula includes the empty basis when `n = 0`. -/
theorem exists_matrixBasisConjugation
    (b : Basis (Fin n) K (Fin n → K)) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      ∀ X : Matrix (Fin n) (Fin n) K,
        (P : Matrix (Fin n) (Fin n) K) * X * (↑P⁻¹ : Matrix (Fin n) (Fin n) K) =
          LinearMap.toMatrix b b (Matrix.toLin' X) := by
  classical
  let e := b.equivFun
  let P₀ : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.toLinearMap
  let Q₀ : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : P₀ * Q₀ = 1 := by
    calc
      P₀ * Q₀ = LinearMap.toMatrix' (e.toLinearMap * e.symm.toLinearMap) := by
        rw [LinearMap.toMatrix'_mul]
      _ = 1 := by
        have he : e.toLinearMap * e.symm.toLinearMap = 1 := by
          apply LinearMap.ext
          intro v
          change e (e.symm v) = v
          exact e.apply_symm_apply v
        rw [he, LinearMap.toMatrix'_one]
  have hQP : Q₀ * P₀ = 1 := by
    calc
      Q₀ * P₀ = LinearMap.toMatrix' (e.symm.toLinearMap * e.toLinearMap) := by
        rw [LinearMap.toMatrix'_mul]
      _ = 1 := by
        have he : e.symm.toLinearMap * e.toLinearMap = 1 := by
          apply LinearMap.ext
          intro v
          change e.symm (e v) = v
          exact e.symm_apply_apply v
        rw [he, LinearMap.toMatrix'_one]
  let P : Matrix.GeneralLinearGroup (Fin n) K := ⟨P₀, Q₀, hPQ, hQP⟩
  refine ⟨P, ?_⟩
  intro X
  change P₀ * X * Q₀ = LinearMap.toMatrix b b (Matrix.toLin' X)
  change P₀ * X * Q₀ =
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ e.symm.toLinearMap)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp]
  simp only [P₀, Q₀, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin, mul_assoc]

end ReductiveGroups
