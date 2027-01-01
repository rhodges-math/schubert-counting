module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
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
public import TauCeti.GroupTheory.Coxeter.Length

/-!
# Subwords and the lifting property

This file gives the subword characterization and both conclusions of the lifting property for
every Coxeter system. It also gives the descent recurrence for Bruhat comparisons.

## Main results

* `subword_property`: Bruhat comparison is represented by subwords of any fixed reduced word.
* `bruhatLE_descent_iff`: multiplying both endpoints by a common right descent preserves comparison.

## Implementation notes

The order is `CoxeterSystem.BruhatLE`; no global order instance is assigned to the group.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.2.
-/

@[expose] public section

namespace BruhatIntervals

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- For a fixed reduced word of `w`, an element is below `w` exactly when a subword evaluates to it.
This is the subword property of Björner–Brenti, Section 2.2. -/
theorem subword_property {u w : W} {word : List S} (hred : cs.IsReduced word)
    (hword : cs.wordProd word = w) :
    cs.BruhatLE u w ↔ ∃ subword : List S, subword.Sublist word ∧ cs.wordProd subword = u := by
  subst w
  exact cs.bruhatLE_iff_exists_sublist_wordProd_eq hred

/-- If `i` lengthens the lower endpoint, that endpoint remains below the right-multiplied upper
endpoint. -/
theorem bruhatLE_mul_of_ascent {u w : W} (h : cs.BruhatLE u w) (i : S)
    (hu : ¬ cs.IsRightDescent u i) :
    cs.BruhatLE u (w * cs.simple i) := by
  obtain ⟨word, hred, hword⟩ := cs.exists_isReduced (w * cs.simple i)
  have hprod : cs.wordProd (word ++ [i]) = w := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hword,
      cs.simple_mul_simple_cancel_right]
  obtain ⟨subword, hsub, hsubprod, hsublen⟩ :=
    h.exists_sublist_wordProd_eq_length_eq (word ++ [i]) hprod
  obtain ⟨initial, last, rfl, hinitial, hlast⟩ := List.sublist_append_iff.mp hsub
  rcases List.sublist_singleton.mp hlast with rfl | rfl
  · rw [List.append_nil] at hsubprod
    rw [hword, ← hsubprod]
    exact cs.bruhatLE_wordProd_of_sublist hred hinitial
  · have hinitialprod : cs.wordProd initial = u * cs.simple i := by
      rw [← hsubprod, cs.wordProd_append, cs.wordProd_singleton,
        cs.simple_mul_simple_cancel_right]
    have hlen := cs.length_wordProd_le initial
    rw [hinitialprod, cs.not_isRightDescent_iff.mp hu] at hlen
    simp only [List.length_append, List.length_singleton] at hsublen
    omega

/-- Multiplying both endpoints by a common right descent preserves a Bruhat comparison. -/
theorem bruhatLE_descent_iff {u w : W} (i : S) (hu : cs.IsRightDescent u i)
    (hw : cs.IsRightDescent w i) :
    cs.BruhatLE u w ↔ cs.BruhatLE (u * cs.simple i) (w * cs.simple i) := by
  constructor
  · intro h
    exact bruhatLE_mul_of_ascent cs (h.mul_simple_of_isRightDescent i hw) i
      (cs.isRightDescent_iff_not_isRightDescent_mul.mp hu)
  · intro h
    simpa only [cs.simple_mul_simple_cancel_right] using
      h.mul_simple_of_not_isRightDescent i
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hw)

end BruhatIntervals
