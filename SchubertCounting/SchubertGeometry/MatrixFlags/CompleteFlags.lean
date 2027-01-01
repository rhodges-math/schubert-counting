module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Preorder.Finite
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Indexed complete flags

A complete flag is indexed by the dimensions of its subspaces. Its range is a maximal chain
of submodules, and taking that range is injective.

## Main definitions

* `SchubertGeometry.MatrixFlags.CompleteFlag`: an indexed complete flag in coordinate space.
* `SchubertGeometry.MatrixFlags.CompleteFlag.ofBasis`: the flag of initial basis spans.
* `SchubertGeometry.MatrixFlags.CompleteFlag.toFlag`: the associated maximal chain.

## Main results

* `SchubertGeometry.MatrixFlags.CompleteFlag.step_finrank`: step dimensions equal their indices.

## Implementation notes

The steps are indexed from zero through the ambient dimension, including both endpoints.
-/

@[expose] public section

namespace SchubertGeometry.MatrixFlags

/-- A complete flag in coordinate space is a chain from zero to the whole space with
one-dimensional successive intervals. -/
structure CompleteFlag (K : Type*) [DivisionRing K] (n : ℕ) where
  /-- The subspace at each rank. -/
  step : Fin (n + 1) → Submodule K (Fin n → K)
  /-- The rank-zero member is zero. -/
  step_zero : step 0 = ⊥
  /-- The rank-`n` member is the whole space. -/
  step_last : step (Fin.last n) = ⊤
  /-- Consecutive subspaces form a cover in the subspace lattice. -/
  step_covBy : ∀ i : Fin n, step i.castSucc ⋖ step i.succ

namespace CompleteFlag

variable {K : Type*} [DivisionRing K] {n : ℕ}

/-- Complete flags are equal when their indexed subspaces are equal. -/
@[ext] theorem ext {F H : CompleteFlag K n} (h : ∀ j, F.step j = H.step j) : F = H := by
  cases F
  cases H
  congr
  exact funext h

/-- Consecutive members of a complete flag are nested. -/
theorem step_castSucc_le_step_succ (F : CompleteFlag K n) (i : Fin n) :
    F.step i.castSucc ≤ F.step i.succ :=
  (F.step_covBy i).le

/-- The subspaces of a complete flag are strictly increasing. -/
theorem step_strictMono (F : CompleteFlag K n) : StrictMono F.step :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (F.step_covBy i).lt

/-- The dimension of each step equals its index. -/
theorem step_finrank (F : CompleteFlag K n) (j : Fin (n + 1)) :
    Module.finrank K (F.step j) = j.val := by
  let rankIndex : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨Module.finrank K (F.step i), Nat.lt_succ_of_le (by
      simpa only [Module.finrank_pi, Fintype.card_fin] using (F.step i).finrank_le)⟩
  have hstrict : StrictMono rankIndex := fun _ _ hij =>
    Submodule.finrank_lt_finrank_of_lt (F.step_strictMono hij)
  exact congrArg Fin.val (hstrict.apply_eq (x := j))

/-- An ordered basis determines the complete flag of its initial spans. -/
noncomputable def ofBasis (b : Module.Basis (Fin n) K (Fin n → K)) : CompleteFlag K n where
  step := b.flag
  step_zero := b.flag_zero
  step_last := b.flag_last
  step_covBy := b.flag_covBy

/-- A basis flag has the initial basis span as its step. -/
theorem ofBasis_step (b : Module.Basis (Fin n) K (Fin n → K)) (j : Fin (n + 1)) :
    (ofBasis b).step j = b.flag j :=
  rfl

/-- The standard flag consists of the initial coordinate subspaces. -/
noncomputable def standardFlag : CompleteFlag K n :=
  ofBasis (Pi.basisFun K (Fin n))

/-- A permutation flag orders the coordinate basis by the permutation values. -/
noncomputable def permutationFlag (v : Equiv.Perm (Fin n)) : CompleteFlag K n :=
  ofBasis ((Pi.basisFun K (Fin n)).reindex v.symm)

/-- The range of an indexed complete flag is a maximal chain of subspaces. -/
def toFlag (F : CompleteFlag K n) : Flag (Submodule K (Fin n → K)) :=
  Flag.rangeFin F.step F.step_zero F.step_last (fun i => (F.step_covBy i).wcovBy)

/-- Membership in the associated maximal chain means equality with an indexed step. -/
theorem mem_toFlag (F : CompleteFlag K n) (U : Submodule K (Fin n → K)) :
    U ∈ F.toFlag ↔ ∃ j : Fin (n + 1), F.step j = U :=
  Iff.rfl

end CompleteFlag

end SchubertGeometry.MatrixFlags
