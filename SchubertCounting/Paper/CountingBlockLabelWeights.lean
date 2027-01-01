module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # Weights and their distribution in a product of labels -/

@[expose] public section

namespace Counting

open Matrix

private def boolTupleFinsetEquiv (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun f := Finset.univ.filter fun i => f i = true
  invFun S i := decide (i ∈ S)
  left_inv f := by
    funext i
    cases h : f i <;> simp [h]
  right_inv S := by
    ext i
    simp

private theorem boolTupleWeight_eq_pow (k : ℕ) (f : Fin k → Bool) :
    (∏ i, if f i = true then 2 else 1) = 2 ^ (boolTupleFinsetEquiv k f).card := by
  change (∏ i : Fin k, if f i = true then 2 else 1) =
    2 ^ (Finset.univ.filter fun i => f i = true).card
  rw [← Finset.prod_filter, Finset.prod_const]

/-- A product of `k` two-label sets of weights one and two has
`k.choose j` members of weight `2 ^ j`, and largest weight `2 ^ k`. -/
theorem labelProduct_weight_histogram {A B : Type*} (k : ℕ)
    (e : A ≃ (Fin k → B)) (base : B ≃ Bool) (weight : A → ℕ) (baseWeight : B → ℕ)
    (hBase : ∀ b, baseWeight b = if base b = true then 2 else 1)
    (hWeight : ∀ a, weight a = ∏ i, baseWeight (e a i)) :
    (∀ j, Nat.card {a // weight a = 2 ^ j} = k.choose j) ∧
      (∀ a, weight a ≤ 2 ^ k) ∧ ∃ a, weight a = 2 ^ k := by
  classical
  let sets := (e.trans (Equiv.piCongrRight (fun _ => base))).trans (boolTupleFinsetEquiv k)
  have hPow (a : A) : weight a = 2 ^ (sets a).card := by
    rw [hWeight]
    simp only [hBase]
    exact boolTupleWeight_eq_pow k (fun i => base (e a i))
  refine ⟨?_, ?_, ?_⟩
  · intro j
    let P := (Finset.univ : Finset (Fin k)).powersetCard j
    have hSlice (a : A) : weight a = 2 ^ j ↔ sets a ∈ P := by
      rw [hPow, Finset.mem_powersetCard]
      constructor
      · intro h
        exact ⟨Finset.subset_univ _, Nat.pow_right_injective (by decide : 2 ≤ 2) h⟩
      · intro h
        rw [h.2]
    have hCard := Nat.card_congr (sets.subtypeEquiv hSlice)
    rw [hCard, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro a
    rw [hPow]
    apply Nat.pow_le_pow_right (by decide)
    simpa only [Fintype.card_fin] using (sets a).card_le_univ
  · refine ⟨sets.symm Finset.univ, ?_⟩
    rw [hPow, Equiv.apply_symm_apply, Finset.card_univ, Fintype.card_fin]

end Counting
