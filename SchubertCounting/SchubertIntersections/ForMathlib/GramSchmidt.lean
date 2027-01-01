module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.LinearAlgebra.Basis.Flag
public import Lean.Elab.Tactic.Omega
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
public import Mathlib.Algebra.CharZero.Quotient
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
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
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
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Continuity of Gram–Schmidt on independent families

Each Gram–Schmidt vector is continuous on linearly independent families.
Normalization remains continuous because these vectors are nonzero there.

## Main results

* `continuousOn_gramSchmidt` gives continuity of orthogonalization.
* `continuousOn_gramSchmidtNormed` gives continuity of normalization.
-/

@[expose] public section

namespace InnerProductSpace

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type w} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]

/-- Every Gram–Schmidt vector varies continuously on the linearly independent families. -/
theorem continuousOn_gramSchmidt (i : ι) :
    ContinuousOn (fun f : ι → E => gramSchmidt 𝕜 f i) {f | LinearIndependent 𝕜 f} := by
  refine WellFounded.induction
    (C := fun k : ι => ContinuousOn (fun f : ι → E => gramSchmidt 𝕜 f k)
      {f | LinearIndependent 𝕜 f})
    (show WellFounded ((· < ·) : ι → ι → Prop) from wellFounded_lt) i ?_
  intro i ih
  have hformula : (fun f : ι → E => gramSchmidt 𝕜 f i) = fun f =>
        f i - ∑ j ∈ Finset.Iio i,
          (inner 𝕜 (gramSchmidt 𝕜 f j) (f i) / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) •
            gramSchmidt 𝕜 f j := by
    funext f
    exact eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 f i).symm
  rw [hformula]
  apply (continuous_apply i).continuousOn.sub
  apply continuousOn_finsetSum
  intro j hj
  have hgj := ih j (Finset.mem_Iio.mp hj)
  have hnorm : ContinuousOn (fun f : ι → E => (‖gramSchmidt 𝕜 f j‖ : 𝕜))
        {f | LinearIndependent 𝕜 f} :=
    RCLike.continuous_ofReal.comp_continuousOn hgj.norm
  apply ((hgj.inner (continuous_apply i).continuousOn).div (hnorm.pow 2) ?_).smul hgj
  intro f hf
  apply pow_ne_zero
  simpa only [ne_eq, RCLike.ofReal_eq_zero, norm_eq_zero] using gramSchmidt_ne_zero j hf

/-- Normalized Gram–Schmidt vectors vary continuously on linearly independent families. -/
theorem continuousOn_gramSchmidtNormed (i : ι) :
    ContinuousOn (fun f : ι → E => gramSchmidtNormed 𝕜 f i)
      {f | LinearIndependent 𝕜 f} := by
  have hg : ContinuousOn (fun f : ι → E => gramSchmidt 𝕜 f i)
      {f | LinearIndependent 𝕜 f} := continuousOn_gramSchmidt i
  have hnorm : ContinuousOn (fun f : ι → E => (‖gramSchmidt 𝕜 f i‖ : 𝕜))
      {f | LinearIndependent 𝕜 f} := RCLike.continuous_ofReal.comp_continuousOn hg.norm
  have hscalar : ContinuousOn (fun f : ι → E => (‖gramSchmidt 𝕜 f i‖ : 𝕜)⁻¹)
      {f | LinearIndependent 𝕜 f} := hnorm.inv₀ fun f hf => by
        simpa only [ne_eq, RCLike.ofReal_eq_zero, norm_eq_zero] using gramSchmidt_ne_zero i hf
  exact hscalar.smul hg

/-- Gram–Schmidt orthonormalization preserves each initial span of a finite basis. -/
theorem gramSchmidtOrthonormalBasis_flag [FiniteDimensional 𝕜 E] {n : ℕ}
    (b : Module.Basis (Fin n) 𝕜 E) (j : Fin (n + 1)) :
    (gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis.flag j = b.flag j := by
  let hdim := Module.finrank_eq_card_basis b
  let o := gramSchmidtOrthonormalBasis hdim b
  change o.toBasis.flag j = b.flag j
  have ho : (fun i => o i) = gramSchmidtNormed 𝕜 b := by
    funext i
    exact gramSchmidtOrthonormalBasis_apply hdim
      ((gramSchmidtNormed_linearIndependent b.linearIndependent).ne_zero i)
  by_cases hj : j.val = n
  · have heq : j = Fin.last n := Fin.ext hj
    rw [heq, Module.Basis.flag_last, Module.Basis.flag_last]
  · let c : Fin n := ⟨j.val, by omega⟩
    change Submodule.span 𝕜 ((fun i => o i) '' Set.Iio c) =
      Submodule.span 𝕜 ((fun i => b i) '' Set.Iio c)
    rw [ho, span_gramSchmidtNormed, span_gramSchmidt_Iio]

end InnerProductSpace
