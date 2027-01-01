module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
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

/-! # The Cramer graph over a commutative ring -/

@[expose] public section

namespace Counting

open Matrix

variable {R ι τ : Type*} [CommRing R] [Fintype τ] [DecidableEq τ]

/-- When the anchor determinant is a unit, Cramer's rule reconstructs the solution
uniquely from the anchor rows. The remaining equations are the cleared Cramer equations. -/
theorem cramerGraph_ring_iff (M : Matrix ι τ R) (J : τ → ι) (g : ι → R)
    (h : IsUnit (M.submatrix J id).det) :
    (∃! s : τ → R, g = M *ᵥ s) ↔
      ∀ i : ι, i ∉ Set.range J →
        (M.submatrix J id).det * g i =
          ((M * (M.submatrix J id).adjugate) *ᵥ (g ∘ J)) i := by
  let B := M.submatrix J id
  let G := g ∘ J
  let s := B⁻¹ *ᵥ G
  have hNum : B.det • (M *ᵥ s) = (M * B.adjugate) *ᵥ G := by
    dsimp only [s]
    rw [mulVec_mulVec, inv_def, Matrix.mul_smul, smul_mulVec, smul_smul,
      Ring.mul_inverse_cancel _ h, one_smul]
  have hAnchors (j : τ) : (M *ᵥ s) (J j) = g (J j) := by
    change (B *ᵥ B⁻¹ *ᵥ G) j = G j
    rw [mulVec_mulVec, mul_nonsing_inv B h, one_mulVec]
  have hUnique (x : τ → R) (hx : g = M *ᵥ x) : x = s := by
    have hG : G = B *ᵥ x := funext fun j => congrFun hx (J j)
    change x = B⁻¹ *ᵥ G
    rw [hG, mulVec_mulVec, nonsing_inv_mul B h, one_mulVec]
  constructor
  · rintro ⟨x, hx, -⟩ i _
    have he : g = M *ᵥ s := hx.trans (congrArg (fun y => M *ᵥ y) (hUnique x hx))
    exact (congrArg (fun y => B.det * y) (congrFun he i)).trans (congrFun hNum i)
  · intro hEq
    refine ⟨s, ?_, hUnique⟩
    funext i
    by_cases hi : i ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hi
      exact (hAnchors j).symm
    · apply h.mul_left_cancel
      exact (hEq i hi).trans (congrFun hNum i).symm

end Counting
