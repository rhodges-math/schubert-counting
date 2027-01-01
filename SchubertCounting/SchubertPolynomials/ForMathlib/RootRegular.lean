module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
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
public import Batteries.Data.List.Pairwise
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

/-! # Regular variable differences

This file extends Mathlib with cancellation by `X i - X j` over any commutative
coefficient ring. A triangular change of variables sends this difference to `X i`.

## Main results

* `isRegular_X_sub_X`: differences of distinct variables are non-zero-divisors.

## Implementation notes

No domain or nontriviality assumption is imposed on the coefficient ring.
-/

@[expose] public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- The difference of two distinct variables is regular over any commutative ring. -/
theorem isRegular_X_sub_X {i j : σ} (hij : i ≠ j) :
    IsRegular (X i - X j : MvPolynomial σ R) := by
  classical
  let f : σ → MvPolynomial σ R := fun k ↦ if k = i then X i + X j else X k
  let g : σ → MvPolynomial σ R := fun k ↦ if k = i then X i - X j else X k
  have hcomp : (aeval g).comp (aeval f) = AlgHom.id R (MvPolynomial σ R) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [f, g, hij.symm]
    · simp [f, g, hk]
  have hinv (p : MvPolynomial σ R) : aeval g (aeval f p) = p :=
    AlgHom.congr_fun hcomp p
  have hroot : aeval f (X i - X j : MvPolynomial σ R) = X i := by
    simp [f, hij.symm]
  suffices h : IsLeftRegular (X i - X j : MvPolynomial σ R) from
    ⟨h, h.right_of_commute (Commute.all _)⟩
  intro p q hpq
  have he := congrArg (aeval f) hpq
  rw [map_mul, map_mul, hroot] at he
  have hc := (isRegular_X (R := R) (n := i)).left he
  have hc' := congrArg (aeval g) hc
  simpa only [hinv] using hc'

end MvPolynomial
