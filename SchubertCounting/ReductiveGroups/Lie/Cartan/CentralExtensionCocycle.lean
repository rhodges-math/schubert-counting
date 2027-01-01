module

public import Mathlib.Algebra.Lie.Extension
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Finset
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
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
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
# Central Extension Cocycle

A central Lie extension has trivial kernel action. Its linear
section defect therefore satisfies the central cocycle identity. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K N S : Type*} [Field K] [LieRing N] [LieAlgebra K N]
  [LieRing S] [LieAlgebra K S]

/-- A central extension has abelian kernel, derived from injectivity of
the inclusion rather than as an extra hypothesis. -/
theorem centralExtension_isLieAbelian (E : LieAlgebra.Extension K N S)
    (hc : ∀ (x : E.L) (z : N), ⁅x, E.incl z⁆ = 0) : IsLieAbelian N := by
  constructor
  intro x y
  apply E.incl_injective
  rw [map_zero, LieHom.map_lie]
  exact hc (E.incl x) y

/-- The action on the kernel constructed from a central extension
is trivial. This applies to the library's own extension module structure. -/
theorem centralExtension_isTrivial [IsLieAbelian N]
    (E : LieAlgebra.Extension K N S)
    (hc : ∀ (x : E.L) (z : N), ⁅x, E.incl z⁆ = 0) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    LieModule.IsTrivial S N := by
  let := E.ringModuleOf
  let := E.lieModuleOf
  constructor
  intro x z
  obtain ⟨y, rfl⟩ := E.proj_surjective x
  rw [E.ringModuleOf_bracket_proj]
  have hz : ⁅y, E.toKer z⁆ = 0 := by
    apply Subtype.ext
    change ⁅y, (E.toKer z : E.L)⁆ = 0
    rw [E.lie_toKer_apply]
    exact hc y z
  rw [hz, map_zero]

/-- The defect cocycle of any linear section of a central extension
satisfies the central (trivial-module) cocycle identity. -/
theorem centralExtension_twoCocycle_identity [IsLieAbelian N]
    (E : LieAlgebra.Extension K N S)
    (hc : ∀ (x : E.L) (z : N), ⁅x, E.incl z⁆ = 0)
    (s : S →ₗ[K] E.L) (hs : Function.LeftInverse E.proj s) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    ∀ x y z : S,
      (E.twoCocycleOf hs).val x ⁅y, z⁆ =
        (E.twoCocycleOf hs).val ⁅x, y⁆ z +
          (E.twoCocycleOf hs).val y ⁅x, z⁆ := by
  let := E.ringModuleOf
  let := E.lieModuleOf
  let := centralExtension_isTrivial E hc
  exact (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial K S N
    (E.twoCocycleOf hs).val).mp (E.twoCocycleOf hs).property

end ReductiveGroups
