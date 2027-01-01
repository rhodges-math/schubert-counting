module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Matrix.Mul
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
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
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# First-order Taylor expansion modulo an ideal

For a polynomial `P` in finitely many variables over a commutative ring and a perturbation `h`
with entries in an ideal `I`, the value `P (y + h)` agrees with `P y` modulo `I`, and with
`P y + ∑ⱼ (∂ⱼ P)(y) hⱼ` modulo `I ^ 2`. This is the estimate behind the degree recursion of
the lifting of solutions over power series rings.
-/

@[expose] public section

namespace SeriesFields

open MvPolynomial

variable {σ A : Type*} [CommRing A]

/-- The Jacobian matrix `(∂ⱼ Fᵢ)(x)` of a square polynomial system at a point. -/
noncomputable def jacobianAt (F : σ → MvPolynomial σ A) (x : σ → A) : Matrix σ σ A :=
  Matrix.of fun i j => eval x (pderiv j (F i))

/-- The entries of the Jacobian matrix are the partial derivatives at `x`. -/
theorem jacobianAt_apply (F : σ → MvPolynomial σ A) (x : σ → A) (i j : σ) :
    jacobianAt F x i j = eval x (pderiv j (F i)) := rfl

/-- A perturbation with entries in an ideal changes the value of a polynomial by an element of
the ideal. -/
theorem eval_add_sub_mem (I : Ideal A) (P : MvPolynomial σ A) (y h : σ → A)
    (hh : ∀ i, h i ∈ I) : eval (y + h) P - eval y P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval (y + h) (p + q) - eval y (p + q) =
        (eval (y + h) p - eval y p) + (eval (y + h) q - eval y q) := by
      simp only [map_add]; ring
    rw [e]; exact I.add_mem hp hq
  | mul_X p i hp =>
    have e : eval (y + h) (p * X i) - eval y (p * X i) =
        (eval (y + h) p - eval y p) * (y i + h i) + eval y p * h i := by
      simp only [map_mul, eval_X, Pi.add_apply]; ring
    rw [e]; exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hh i))

variable [Fintype σ]

/-- First-order Taylor expansion: modulo `I ^ 2`, the value at `y + h` is the value at `y` plus
the Jacobian applied to `h`, when the entries of `h` lie in `I`. -/
theorem eval_add_sub_sub_mem (I : Ideal A) (P : MvPolynomial σ A) (y h : σ → A)
    (hh : ∀ i, h i ∈ I) :
    eval (y + h) P - eval y P - ∑ j, eval y (pderiv j P) * h j ∈ I ^ 2 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval (y + h) (p + q) - eval y (p + q) - ∑ j, eval y (pderiv j (p + q)) * h j =
        (eval (y + h) p - eval y p - ∑ j, eval y (pderiv j p) * h j) +
        (eval (y + h) q - eval y q - ∑ j, eval y (pderiv j q) * h j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hs : ∑ j, eval y (pderiv j (p * X i)) * h j =
        (∑ j, eval y (pderiv j p) * h j) * y i + eval y p * h i := by
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
    have e : eval (y + h) (p * X i) - eval y (p * X i) - ∑ j, eval y (pderiv j (p * X i)) * h j =
        (eval (y + h) p - eval y p - ∑ j, eval y (pderiv j p) * h j) * y i +
        (eval (y + h) p - eval y p) * h i := by
      rw [hs]; simp only [map_mul, eval_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (eval_add_sub_mem I p y h hh) (hh i)

end SeriesFields
