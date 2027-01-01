module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar
public import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Reduced words on two simple indices

A reduced word on two simple indices alternates whenever its product has a right ascent at the
first index. If their Coxeter exponent is finite, the length is strictly less than that exponent.

## Main results

* `reduced_word_eq_alternating`: a right ascent determines the alternating word.
* `alternating_length_lt`: its length is less than the finite Coxeter exponent.

## Implementation notes

`CoxeterSystem.alternatingWord i j n` has length `n` and ends at `j` when `n` is positive.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Proposition 4.2.5.
-/

@[expose] public section

namespace BruhatIntervals

variable {Index W : Type*} [Group W] {matrix : CoxeterMatrix Index}
  (cs : CoxeterSystem matrix W)

/-- A reduced word on `i` and `j` whose product has a right ascent at `i` alternates and ends
at `j` whenever it is nonempty. -/
theorem reduced_word_eq_alternating (i j : Index) {word : List Index}
    (hred : cs.IsReduced word) (hletters : ∀ a ∈ word, a = i ∨ a = j)
    (hascent : ¬ cs.IsRightDescent (cs.wordProd word) i) :
    word = CoxeterSystem.alternatingWord i j word.length := by
  induction word using List.reverseRecOn generalizing i j with
  | nil => rfl
  | append_singleton word a ih =>
    have hredword : cs.IsReduced word := by simpa using hred.take word.length
    have hnotlast : ¬ cs.IsRightDescent (cs.wordProd word) a := by
      rw [cs.not_isRightDescent_iff, hredword.eq]
      simpa only [cs.wordProd_append, cs.wordProd_singleton, List.length_append,
        List.length_singleton] using hred.eq
    have hdesc : cs.IsRightDescent (cs.wordProd (word ++ [a])) a := by
      apply cs.isRightDescent_iff_not_isRightDescent_mul.mpr
      simpa only [cs.wordProd_append, cs.wordProd_singleton,
        cs.simple_mul_simple_cancel_right] using hnotlast
    rcases hletters a (by simp) with hai | haj
    · subst a
      exact False.elim (hascent hdesc)
    · subst a
      have hword := ih j i hredword
        (fun letter hletter => (hletters letter (List.mem_append_left [j] hletter)).symm)
        hnotlast
      rw [List.length_append, List.length_singleton, CoxeterSystem.alternatingWord_succ,
        List.concat_eq_append]
      exact congrArg (fun initial => initial ++ [j]) hword

/-- A reduced two-letter word whose product has a right ascent at its first index has length
less than the finite Coxeter exponent of the two indices. -/
theorem alternating_length_lt (i j : Index) {word : List Index}
    (hred : cs.IsReduced word) (hletters : ∀ a ∈ word, a = i ∨ a = j)
    (hascent : ¬ cs.IsRightDescent (cs.wordProd word) i) (hfinite : matrix i j ≠ 0) :
    word.length < matrix i j := by
  have hword := reduced_word_eq_alternating cs i j hred hletters hascent
  have hredsucc : cs.IsReduced (word ++ [i]) := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton,
      cs.not_isRightDescent_iff.mp hascent, hred.eq, List.length_append,
      List.length_singleton]
  have hredalt : cs.IsReduced (CoxeterSystem.alternatingWord j i (word.length + 1)) := by
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, ← hword]
    exact hredsucc
  by_contra hge
  exact cs.not_isReduced_alternatingWord j i (by rwa [matrix.symmetric j i])
    (by rw [matrix.symmetric j i]; omega) hredalt

end BruhatIntervals
