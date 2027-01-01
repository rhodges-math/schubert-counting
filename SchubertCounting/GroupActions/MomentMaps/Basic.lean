module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
public import Batteries.Linter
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
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-! # Moment maps of finite complex weight spaces

Norm-square centers of mass are independent of the nonzero representative of
an analytic projective point. Their values belong to the convex hull of the
weights whose coordinates are nonzero.

## References

* E. Tsukerman and L. Williams, *Bruhat interval polytopes*, Adv. Math. 285 (2015), 766–810,
  Definition 6.18.
-/

@[expose] public section

namespace GroupActions

noncomputable section

/-- Projectivization carries the quotient topology of its nonzero vectors. -/
instance projectivizationTopology {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] : TopologicalSpace (Projectivization K V) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid K V)))

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]

/-- The total norm-square of a nonzero finite complex vector is positive. -/
theorem sum_normSq_pos (z : I → ℂ) (hz : z ≠ 0) :
    0 < ∑ i, Complex.normSq (z i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  apply Finset.sum_pos'
  · intro j _
    exact Complex.normSq_nonneg _
  · exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- A common nonzero complex scalar does not change the norm-square center of mass. -/
theorem centerMass_normSq_smul (weight : I → E) (z : I → ℂ) (a : ℂ) (ha : a ≠ 0) :
    Finset.univ.centerMass (fun i => Complex.normSq ((a • z) i)) weight =
      Finset.univ.centerMass (fun i => Complex.normSq (z i)) weight := by
  have hs : (fun i => Complex.normSq ((a • z) i)) =
      Complex.normSq a • (fun i => Complex.normSq (z i)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
  rw [hs]
  exact Finset.centerMass_smul_left (t := Finset.univ) (w := fun i => Complex.normSq (z i))
    (z := weight) (c := Complex.normSq a) (Complex.normSq_pos.mpr ha).ne'

/-- The moment map is the norm-square center of mass of a projective representative. -/
def momentMap (weight : I → E) : Projectivization ℂ (I → ℂ) → E :=
  Projectivization.lift
    (fun z => Finset.univ.centerMass (fun i => Complex.normSq (z.val i)) weight)
    (by
      intro z z' a h
      have ha : a ≠ 0 := by
        intro hzero
        apply z.property
        rw [h, hzero, zero_smul]
      change Finset.univ.centerMass (fun i => Complex.normSq (z.val i)) weight = _
      rw [h]
      exact centerMass_normSq_smul weight z'.val a ha)

/-- The moment map has the norm-square formula on every nonzero representative. -/
theorem momentMap_mk (weight : I → E) (z : I → ℂ) (hz : z ≠ 0) :
    momentMap weight (Projectivization.mk ℂ z hz) =
      Finset.univ.centerMass (fun i => Complex.normSq (z i)) weight := rfl

omit [Fintype I] in
/-- The weight polytope is the convex hull of the supported projective weights. -/
def weightPolytope (weight : I → E) : Projectivization ℂ (I → ℂ) → Set E :=
  Projectivization.lift (fun z => convexHull ℝ (weight '' Function.support z.val))
    (by
      intro z z' a h
      have ha : a ≠ 0 := by
        intro hzero
        apply z.property
        rw [h, hzero, zero_smul]
      change convexHull ℝ (weight '' Function.support z.val) = _
      rw [h, Function.support_const_smul_of_ne_zero a z'.val ha])

omit [Fintype I] in
/-- Supported coordinates compute the weight polytope of a projective point. -/
theorem weightPolytope_mk (weight : I → E) (z : I → ℂ) (hz : z ≠ 0) :
    weightPolytope weight (Projectivization.mk ℂ z hz) =
      convexHull ℝ (weight '' Function.support z) := rfl

/-- Every projective moment value belongs to its supported weight polytope. -/
theorem momentMap_mem_weightPolytope (weight : I → E)
    (p : Projectivization ℂ (I → ℂ)) : momentMap weight p ∈ weightPolytope weight p := by
  classical
  refine Projectivization.ind ?_ p
  intro z hz
  rw [momentMap_mk, weightPolytope_mk, ← Finset.centerMass_filter_ne_zero]
  apply Finset.centerMass_mem_convexHull
  · intro i _
    exact Complex.normSq_nonneg _
  · simpa only [Finset.sum_filter_ne_zero] using sum_normSq_pos z hz
  · intro i hi
    refine Set.mem_image_of_mem weight ?_
    exact Complex.normSq_eq_zero.not.mp (Finset.mem_filter.mp hi).2

/-- The moment map is continuous for the analytic quotient topology on projective space. -/
theorem momentMap_continuous [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (weight : I → E) : Continuous (momentMap weight) := by
  change Continuous (Quotient.lift _ _)
  apply Continuous.quotient_lift
  have hcoord (i : I) : Continuous
      (fun z : {z : I → ℂ // z ≠ 0} => Complex.normSq (z.val i)) :=
    Complex.continuous_normSq.comp ((continuous_apply i).comp continuous_subtypeVal)
  have hden : Continuous (fun z : {z : I → ℂ // z ≠ 0} =>
      ∑ i, Complex.normSq (z.val i)) :=
    continuous_finsetSum _ (fun i _ => hcoord i)
  have hnum : Continuous (fun z : {z : I → ℂ // z ≠ 0} =>
      ∑ i, Complex.normSq (z.val i) • weight i) :=
    continuous_finsetSum _ (fun i _ => (hcoord i).smul continuous_const)
  refine ((hden.inv₀ (fun z => (sum_normSq_pos z.val z.property).ne')).smul hnum).congr ?_
  intro z
  rfl

end

end GroupActions
