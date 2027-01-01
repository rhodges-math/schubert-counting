module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Reflection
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
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.FiniteSpan
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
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
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The geometric bilinear form of a Coxeter matrix

The free real vector space on the simple indices carries the symmetric form with Gram entries
`-cos (π / mᵢⱼ)`. Its simple roots have squared length one and define linear reflections.

## Main definitions

* `geometricRoot`: the basis vector at a simple index.
* `geometricForm`: the bilinear form determined by the Coxeter matrix.
* `geometricCoroot`: the linear functional twice pairing with a simple root.
* `geometricReflection`: the reflection in a simple root.

## Main results

* `geometricForm_isSymm`: the geometric form is symmetric.
* `geometricReflection_commute`: exponent two gives commuting simple reflections.

## Implementation notes

The space is a finitely supported function space, so the simple index type may be infinite. An
infinite Coxeter exponent is represented by `0`, for which real division gives Gram entry `-1`.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), Chapter 4.
-/

@[expose] public section

namespace BruhatIntervals

variable {S : Type*} (M : CoxeterMatrix S)

/-- The simple root at `i` in the free real vector space on the simple indices. -/
noncomputable def geometricRoot (i : S) : S →₀ ℝ := Finsupp.single i 1

/-- The geometric bilinear form with Gram entries `-cos (π / mᵢⱼ)`. -/
noncomputable def geometricForm : LinearMap.BilinForm ℝ (S →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun i =>
    Finsupp.linearCombination ℝ (fun j => -Real.cos (Real.pi / (M i j : ℝ))))

/-- The value of the geometric form on two simple roots is its Coxeter Gram entry. -/
theorem geometricForm_root (i j : S) :
    geometricForm M (geometricRoot i) (geometricRoot j) =
      -Real.cos (Real.pi / (M i j : ℝ)) := by
  simp only [geometricForm, geometricRoot, Finsupp.linearCombination_single, one_smul]

/-- Every simple root has squared length one for the geometric form. -/
theorem geometricForm_root_self (i : S) :
    geometricForm M (geometricRoot i) (geometricRoot i) = 1 := by
  rw [geometricForm_root, M.diagonal]
  simp only [Nat.cast_one, div_one, Real.cos_pi, neg_neg]

/-- The geometric bilinear form is symmetric. -/
theorem geometricForm_isSymm : (geometricForm M).IsSymm := by
  apply (LinearMap.BilinForm.isSymm_iff_basis (Finsupp.basisSingleOne)).mpr
  intro i j
  change geometricForm M (geometricRoot i) (geometricRoot j) =
    geometricForm M (geometricRoot j) (geometricRoot i)
  rw [geometricForm_root, geometricForm_root, M.symmetric]

/-- The coroot functional of a simple root is twice its pairing with the geometric form. -/
noncomputable def geometricCoroot (i : S) : Module.Dual ℝ (S →₀ ℝ) :=
  (2 : ℝ) • geometricForm M (geometricRoot i)

/-- Evaluating a simple coroot on a simple root gives twice the corresponding Gram entry. -/
theorem geometricCoroot_root (i j : S) :
    geometricCoroot M i (geometricRoot j) =
      -2 * Real.cos (Real.pi / (M i j : ℝ)) := by
  simp only [geometricCoroot, LinearMap.smul_apply, smul_eq_mul, geometricForm_root]
  ring

/-- A simple coroot takes the value two on its simple root. -/
theorem geometricCoroot_root_self (i : S) :
    geometricCoroot M i (geometricRoot i) = 2 := by
  simp only [geometricCoroot, LinearMap.smul_apply, smul_eq_mul, geometricForm_root_self,
    mul_one]

/-- The linear reflection in a simple root of the geometric space. -/
noncomputable def geometricReflection (i : S) : (S →₀ ℝ) ≃ₗ[ℝ] (S →₀ ℝ) :=
  Module.reflection (geometricCoroot_root_self M i)

/-- A simple reflection subtracts twice the pairing with its simple root. -/
theorem geometricReflection_apply (i : S) (x : S →₀ ℝ) :
    geometricReflection M i x =
      x - (2 * geometricForm M (geometricRoot i) x) • geometricRoot i := by
  simp only [geometricReflection, Module.reflection_apply, geometricCoroot,
    LinearMap.smul_apply, smul_eq_mul]

/-- A simple reflection sends its simple root to its negative. -/
theorem geometricReflection_root_self (i : S) :
    geometricReflection M i (geometricRoot i) = -geometricRoot i :=
  Module.reflection_apply_self (geometricCoroot_root_self M i)

/-- A simple reflection has square equal to the identity. -/
theorem geometricReflection_sq (i : S) : geometricReflection M i ^ 2 = 1 := by
  apply LinearEquiv.ext
  intro x
  rw [pow_two, mul_apply_eq_comp]
  exact Module.involutive_reflection (geometricCoroot_root_self M i) x

/-- Simple roots are linearly independent in the geometric space. -/
theorem geometricRoot_linearIndependent : LinearIndependent ℝ (geometricRoot (S := S)) :=
  Finsupp.basisSingleOne.linearIndependent

/-- An exponent two in the Coxeter matrix gives commuting simple geometric reflections. -/
theorem geometricReflection_commute {i j : S} (h : M i j = 2) :
    Commute (geometricReflection M i) (geometricReflection M j) := by
  have hij : geometricCoroot M i (geometricRoot j) = 0 := by
    rw [geometricCoroot_root, h]
    simp only [Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero]
  have hji : geometricCoroot M j (geometricRoot i) = 0 := by
    rw [geometricCoroot_root, M.symmetric j i, h]
    simp only [Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero]
  change geometricReflection M i * geometricReflection M j =
    geometricReflection M j * geometricReflection M i
  apply LinearEquiv.ext
  intro x
  simp only [geometricReflection, mul_apply_eq_comp, Module.reflection_apply,
    map_sub, map_smul, hij, hji, zero_smul, sub_zero]
  abel

end BruhatIntervals
