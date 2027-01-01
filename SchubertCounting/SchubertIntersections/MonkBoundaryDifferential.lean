module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Control.Applicative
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
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-! # Invertible boundary differential with a free pencil parameter -/

@[expose] public section

namespace SchubertIntersections

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An invertible tangential differential and a nonzero normal coefficient give an invertible
block-triangular differential, even with terms in the free parameter. -/
noncomputable def monkBoundaryDifferential (A : E ≃L[𝕜] F) (v w : F) (δ ε : 𝕜) (hδ : δ ≠ 0) :
    ((E × 𝕜) × 𝕜) ≃L[𝕜] ((F × 𝕜) × 𝕜) where
  toLinearEquiv :=
    { toFun := fun z => ((A z.1.1 + z.1.2 • v + z.2 • w, δ * z.1.2 + ε * z.2), z.2)
      invFun := fun z =>
        let t := δ⁻¹ * (z.1.2 - ε * z.2)
        ((A.symm (z.1.1 - t • v - z.2 • w), t), z.2)
      left_inv := by
        rintro ⟨⟨x, t⟩, s⟩
        have ht : δ⁻¹ * (δ * t + ε * s - ε * s) = t := by
          rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
        change ((A.symm (A x + t • v + s • w -
          (δ⁻¹ * (δ * t + ε * s - ε * s)) • v - s • w),
          δ⁻¹ * (δ * t + ε * s - ε * s)), s) = ((x, t), s)
        rw [ht, show A x + t • v + s • w - t • v - s • w = A x by abel, A.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨y, r⟩, s⟩
        let t := δ⁻¹ * (r - ε * s)
        have hr : δ * t + ε * s = r := by
          rw [show t = δ⁻¹ * (r - ε * s) from rfl, ← mul_assoc,
            mul_inv_cancel₀ hδ, one_mul, sub_add_cancel]
        change ((A (A.symm (y - t • v - s • w)) + t • v + s • w, δ * t + ε * s), s) =
          ((y, r), s)
        rw [hr, A.apply_symm_apply, show y - t • v - s • w + t • v + s • w = y by abel]
      map_add' := by
        rintro ⟨⟨x, t⟩, s⟩ ⟨⟨x', t'⟩, s'⟩
        apply Prod.ext
        · apply Prod.ext
          · change A (x + x') + (t + t') • v + (s + s') • w =
              (A x + t • v + s • w) + (A x' + t' • v + s' • w)
            rw [map_add, add_smul, add_smul]
            abel
          · change δ * (t + t') + ε * (s + s') = (δ * t + ε * s) + (δ * t' + ε * s')
            ring
        · rfl
      map_smul' := by
        rintro c ⟨⟨x, t⟩, s⟩
        apply Prod.ext
        · apply Prod.ext
          · change A (c • x) + (c * t) • v + (c * s) • w = c • (A x + t • v + s • w)
            simp only [map_smul, smul_add, mul_smul]
          · change δ * (c * t) + ε * (c * s) = c * (δ * t + ε * s)
            ring
        · rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end SchubertIntersections
