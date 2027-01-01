module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Analytic.Polynomial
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
public import Mathlib.Algebra.Group.Pointwise.Set.Card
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
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology

/-! # Null images from lower-dimensional complex coordinate spaces

Embed the source coordinates in the target coordinates and extend the map by ignoring
the remaining coordinates. Its real derivative has a nonzero dummy-coordinate kernel
vector, so equal-dimensional Sard gives a null image without an openness assumption.
-/

@[expose] public section

namespace AnalyticNullSets

open Set MeasureTheory
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real-differentiable map from fewer real or complex coordinates has a
null image of its domain. -/
theorem volume_image_of_card_lt {𝕜 : Type*} [RCLike 𝕜]
    [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume : Measure 𝕜)]
    {s : Set (ι → 𝕜)} {f : (ι → 𝕜) → κ → 𝕜}
    (hcard : Fintype.card ι < Fintype.card κ) (hf : DifferentiableOn ℝ f s) :
    volume (f '' s) = 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard.le
  have hnotSurjective : ¬ Function.Surjective e := by
    intro hsurjective
    exact (not_le_of_gt hcard) (Fintype.card_le_of_surjective e hsurjective)
  obtain ⟨j, hj⟩ := not_forall.mp hnotSurjective
  have hjne (i : ι) : e i ≠ j := fun heq => hj ⟨i, heq⟩
  let projection : (κ → 𝕜) →L[ℝ] (ι → 𝕜) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  let extendedSource : Set (κ → 𝕜) := projection ⁻¹' s
  let extendedMap : (κ → 𝕜) → κ → 𝕜 := f ∘ projection
  let derivative (z : κ → 𝕜) : (κ → 𝕜) →L[ℝ] (κ → 𝕜) :=
    (fderivWithin ℝ f s (projection z)).comp projection
  have hprojectionSingle : projection (Pi.single j (1 : 𝕜)) = 0 := by
    funext i
    change (Pi.single j (1 : 𝕜) : κ → 𝕜) (e i) = 0
    simp [hjne i]
  have hsingle : Pi.single j (1 : 𝕜) ≠ (0 : κ → 𝕜) := by
    intro hzero
    have hvalue := congrFun hzero j
    simp at hvalue
  have hdet (z : κ → 𝕜) : (derivative z).det = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hkernel
    have hinjective := LinearMap.ker_eq_bot.mp hkernel
    apply hsingle
    apply hinjective
    change (fderivWithin ℝ f s (projection z)) (projection (Pi.single j (1 : 𝕜))) =
      (fderivWithin ℝ f s (projection z)) (projection 0)
    simp only [hprojectionSingle, map_zero]
  have hnull : volume (extendedMap '' extendedSource) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := derivative)
    · intro z hz
      exact (hf (projection z) hz).hasFDerivWithinAt.comp z
        projection.hasFDerivAt.hasFDerivWithinAt (fun _ hx => hx)
    · intro z _
      exact hdet z
  apply measure_mono_null _ hnull
  rintro _ ⟨x, hx, rfl⟩
  let z : κ → 𝕜 := Function.extend e x 0
  have hprojection : projection z = x := by
    funext i
    exact e.injective.extend_apply x 0 i
  refine ⟨z, ?_, ?_⟩
  · change projection z ∈ s
    rw [hprojection]
    exact hx
  · change f (projection z) = f x
    rw [hprojection]

/-- The same lower-dimensional null-image result for complex-differentiable maps. -/
theorem volume_image_of_complex_card_lt {s : Set (ι → ℂ)} {f : (ι → ℂ) → κ → ℂ}
    (hcard : Fintype.card ι < Fintype.card κ) (hf : DifferentiableOn ℂ f s) :
    volume (f '' s) = 0 :=
  volume_image_of_card_lt hcard (hf.restrictScalars ℝ)

/-- Every polynomial map from fewer complex coordinates has a null image of any source set. -/
theorem volume_polynomial_image_of_card_lt (p : κ → MvPolynomial ι ℂ)
    (hcard : Fintype.card ι < Fintype.card κ) (s : Set (ι → ℂ)) :
    volume ((fun x k => MvPolynomial.aeval x (p k)) '' s) = 0 := by
  apply volume_image_of_complex_card_lt hcard
  intro x _
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  apply AnalyticAt.pi
  intro k
  exact AnalyticOnNhd.eval_continuousLinearMap
    (ContinuousLinearMap.id ℂ (ι → ℂ)) (p k) x (mem_univ x)

end AnalyticNullSets
