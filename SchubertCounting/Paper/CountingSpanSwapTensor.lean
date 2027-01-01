module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.Abel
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
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-! # Tensor identities for adjacent row operations

The braid relation follows when two of the three pair corrections agree. The rank-one
root calculation uses the same two-equal property for the values of a row pair and its sum.
-/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The additive tensor correction of an exchange in processing order. -/
def rowSwapTensor (a b correction : V) : V ⊗[ℚ] V := (a - b) ⊗ₜ[ℚ] correction

/-- Interchanging the two rows a second time cancels the tensor correction. -/
theorem rowSwapTensor_add_reverse (a b correction : V) :
    rowSwapTensor a b correction + rowSwapTensor b a correction = 0 := by
  simp only [rowSwapTensor, TensorProduct.sub_tmul]
  abel

/-- The two length-three exchange sequences add the same tensor. -/
theorem rowSwapTensor_braid (a b c x y z t : V) (h : x = y ∨ y = z ∨ z = x) :
    rowSwapTensor a b x + rowSwapTensor (a + x) (c + z) (y + t) + rowSwapTensor b c z =
      rowSwapTensor (b + x) (c + y) (z + t) + rowSwapTensor a c y +
        rowSwapTensor (a + y) (b + z) (x + t) := by
  rcases h with rfl | rfl | h
  · simp only [rowSwapTensor, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  · simp only [rowSwapTensor, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  · subst z
    simp only [rowSwapTensor, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel

/-- The root subgroup identity for a unit lower shear has no excess tensor correction. -/
theorem rootShearTensor_one (a b c d : V) (h : a = b ∨ b = c ∨ c = a) :
    (a - b) ⊗ₜ[ℚ] (a + b - d) + (c - a) ⊗ₜ[ℚ] (c + a - d) =
      (c - b) ⊗ₜ[ℚ] (c + b - d) := by
  rcases h with rfl | rfl | h
  · simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel
  · simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel
  · subst c
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel

end Counting
