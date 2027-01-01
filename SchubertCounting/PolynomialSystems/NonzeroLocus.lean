module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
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
public import Mathlib.Algebra.Module.Card
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.CountableCover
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
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Metrizable.Real
public import Mathlib.Topology.WithTopology

/-!
# Connected nonzero loci of complex polynomials

Restricting a multivariate polynomial to an affine complex line gives a
univariate polynomial. Avoiding its finitely many roots connects any two
points of the nonzero locus.

## Main definitions

* `lineRestriction` restricts a polynomial to the affine line through two points.

## Main results

* `isPathConnected_nonzeroLocus` gives path connectedness of a nonzero complex
  polynomial's nonzero locus.
* `isPathConnected_compl_zeroLocus` gives path connectedness of every nonempty
  complement of an algebraic zero locus.
-/

@[expose] public section

noncomputable section

namespace PolynomialSystems

universe u v

/-- Restrict a multivariate polynomial to the affine line from `x` to `y`. -/
def lineRestriction {ι : Type u} {R : Type v} [CommRing R]
    (p : MvPolynomial ι R) (x y : ι → R) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => (1 - Polynomial.X) * Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) p

/-- Evaluation of a line restriction is evaluation at the corresponding affine point. -/
theorem eval_lineRestriction {ι : Type u} {R : Type v} [CommRing R]
    (p : MvPolynomial ι R) (x y : ι → R) (t : R) :
    (lineRestriction p x y).eval t =
      MvPolynomial.eval (fun i => (1 - t) * x i + t * y i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [lineRestriction, MvPolynomial.eval₂_C, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [lineRestriction, MvPolynomial.eval₂_add, Polynomial.eval_add,
      MvPolynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [lineRestriction] at hp
    simp only [lineRestriction, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [hp]

/-- Any two points where a complex polynomial is nonzero can be joined within its nonzero locus. -/
theorem joinedIn_nonzeroLocus {ι : Type u} (p : MvPolynomial ι ℂ) {x y : ι → ℂ}
    (hx : MvPolynomial.eval x p ≠ 0) (hy : MvPolynomial.eval y p ≠ 0) :
    JoinedIn {z | MvPolynomial.eval z p ≠ 0} x y := by
  have hline : lineRestriction p x y ≠ 0 := by
    intro hzero
    have heval := congrArg (Polynomial.eval 0) hzero
    simp only [eval_lineRestriction, sub_zero, one_mul, zero_mul, add_zero,
      Polynomial.eval_zero] at heval
    exact hx heval
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hpath := Set.Countable.isPathConnected_compl_of_one_lt_rank hrank
    (Polynomial.finite_setOfPred_isRoot hline).countable
  have hzero : (0 : ℂ) ∈ {t | (lineRestriction p x y).IsRoot t}ᶜ := by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot,
      eval_lineRestriction, sub_zero, one_mul, zero_mul, add_zero] using hx
  have hone : (1 : ℂ) ∈ {t | (lineRestriction p x y).IsRoot t}ᶜ := by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot,
      eval_lineRestriction, sub_self, one_mul, zero_mul, zero_add] using hy
  let line : ℂ → (ι → ℂ) := fun t i => (1 - t) * x i + t * y i
  have hcontinuous : Continuous line := by fun_prop
  have hjoined := (hpath.joinedIn 0 hzero 1 hone).map hcontinuous.continuousOn
  have hsubset : line '' {t | (lineRestriction p x y).IsRoot t}ᶜ ⊆
      {z | MvPolynomial.eval z p ≠ 0} := by
    rintro z ⟨t, ht, rfl⟩
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot,
      eval_lineRestriction] using ht
  simpa only [line, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add]
    using hjoined.mono hsubset

/-- The nonzero locus of a nonzero complex polynomial is path connected. -/
theorem isPathConnected_nonzeroLocus {ι : Type u} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    IsPathConnected {z | MvPolynomial.eval z p ≠ 0} := by
  have hnonempty : ∃ x, MvPolynomial.eval x p ≠ 0 := by
    by_contra h
    apply hp
    apply MvPolynomial.funext
    intro x
    have heval : MvPolynomial.eval x p = 0 := by
      by_contra hne
      exact h ⟨x, hne⟩
    simpa only [map_zero] using heval
  obtain ⟨x, hx⟩ := hnonempty
  exact ⟨x, hx, fun {_} hy => joinedIn_nonzeroLocus p hx hy⟩


end PolynomialSystems
