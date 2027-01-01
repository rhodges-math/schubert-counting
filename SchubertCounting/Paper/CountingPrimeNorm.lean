module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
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
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# The sum of absolute coefficients

The sum of the absolute values of the integer coefficients of any entry of `H` or `E` is at most
`M₀`. For `f ∈ ℤ[q]`, `absSum f = ∑ |f_m|`. It is subadditive and submultiplicative, bounds every
coefficient, and the determinant expansion bounds it on determinants (`absSum_det_le`).
-/

@[expose] public section

namespace Counting

open MvPolynomial Finset

variable {σ : Type*}

/-- The sum of the absolute values of the coefficients of `f ∈ ℤ[q]`. -/
def absSum (f : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ f.support, (f.coeff m).natAbs

/-- `absSum` as a sum over any superset of the support. -/
theorem absSum_eq_of_subset (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    absSum f = ∑ m ∈ s, (f.coeff m).natAbs := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, Int.natAbs_zero]

/-- The norm of `0` is `0`. -/
@[simp] theorem absSum_zero : absSum (0 : MvPolynomial σ ℤ) = 0 := by simp [absSum]

/-- The norm of a monomial is the absolute value of its coefficient. -/
theorem absSum_monomial (m : σ →₀ ℕ) (c : ℤ) : absSum (monomial m c) = c.natAbs := by
  classical
  rw [absSum_eq_of_subset _ (support_monomial_subset), Finset.sum_singleton, coeff_monomial]
  simp

/-- The norm is subadditive. -/
theorem absSum_add_le (f g : MvPolynomial σ ℤ) : absSum (f + g) ≤ absSum f + absSum g := by
  classical
  rw [absSum_eq_of_subset (f + g) support_add, absSum_eq_of_subset f subset_union_left,
    absSum_eq_of_subset g subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    simp only [AddMonoidAlgebra.coeff_add, add_apply]; exact Int.natAbs_add_le _ _

/-- The norm is invariant under negation. -/
@[simp] theorem absSum_neg (f : MvPolynomial σ ℤ) : absSum (-f) = absSum f := by
  simp [absSum]

/-- The norm of a finite sum is at most the sum of the norms. -/
theorem absSum_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    absSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, absSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (absSum_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- `f` is the sum of its terms. -/
theorem absSum_eq_sum_monomial (f : MvPolynomial σ ℤ) :
    f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum

/-- The norm is submultiplicative. -/
theorem absSum_mul_le (f g : MvPolynomial σ ℤ) : absSum (f * g) ≤ absSum f * absSum g := by
  conv_lhs => rw [absSum_eq_sum_monomial f, absSum_eq_sum_monomial g, Finset.sum_mul_sum]
  refine (absSum_sum_le _ _).trans ?_
  rw [absSum, absSum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (absSum_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, absSum_monomial, Int.natAbs_mul]

/-- The norm of `1` is `1`. -/
theorem absSum_one : absSum (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, absSum_monomial]; rfl

/-- The norm of a finite product is at most the product of the norms. -/
theorem absSum_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    absSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, absSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, absSum_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (absSum_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- The norm of a variable is `1`. -/
theorem absSum_X (i : σ) : absSum (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, absSum_monomial]; rfl

/-- The norm is invariant under multiplication by a unit. -/
theorem absSum_units_smul (u : ℤˣ) (f : MvPolynomial σ ℤ) : absSum (u • f) = absSum f := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- **The determinant expansion**: `absSum det A ≤ k! M^k` if every entry has `absSum ≤ M`. -/
theorem absSum_det_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ (MvPolynomial σ ℤ)) {M : ℕ} (hA : ∀ i j, absSum (A i j) ≤ M) :
    absSum A.det ≤ (Fintype.card κ).factorial * M ^ Fintype.card κ := by
  rw [Matrix.det_apply]
  refine (absSum_sum_le _ _).trans ?_
  rw [← Fintype.card_perm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [absSum_units_smul]
  refine (absSum_prod_le _ _).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ => hA _ _

end Counting
