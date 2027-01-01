module

public import Mathlib.Algebra.Order.Ring.Int
public import Lean.Elab.Tactic.Omega
public import Mathlib.GroupTheory.Perm.Basic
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
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Term
public import Lean.ExtraModUses
public import Lean.Meta.AppBuilder
public import Lean.Meta.CollectMVars
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Recognizing coordinate reflection functionals

The two probes `eᵢ-eₖ` and `eⱼ-eₖ` force the intermediate functional value. When there are
only two coordinate labels, the prescribed value on `eᵢ-eⱼ` already determines every difference.
-/

@[expose] public section

namespace Function

/-- An integral reflection preserving the bounds of coordinate roots swaps its two labels. -/
theorem coordinate_reflection_coeff {α : Type*} [DecidableEq α] (c : α → ℤ) (i j : α)
    (hij : i ≠ j) (hself : c i - c j = 2)
    (hbound : ∀ a b, a ≠ b → ∀ k,
      let value : ℤ := (if k = a then 1 else 0) - (if k = b then 1 else 0) -
        (c a - c b) * ((if k = i then 1 else 0) - (if k = j then 1 else 0));
      -1 ≤ value ∧ value ≤ 1) :
    ∀ a b, c a - c b =
      ((if a = i then 1 else 0) - (if a = j then 1 else 0)) -
        ((if b = i then 1 else 0) - (if b = j then 1 else 0)) := by
  have hinter : ∀ k, k ≠ i → k ≠ j → c i - c k = 1 := by
    intro k hki hkj
    have hu := hbound i k (Ne.symm hki) j
    have hv := hbound j k (Ne.symm hkj) i
    simp only [ite_eq_right (Ne.symm hij), ite_eq_right (Ne.symm hkj), ite_true,
      ite_eq_right hij, ite_eq_right (Ne.symm hki), sub_zero, zero_sub,
      mul_neg_one, sub_neg_eq_add, zero_add, mul_one] at hu hv
    omega
  have hci : ∀ a, c i - c a = if a = i then 0 else if a = j then 2 else 1 := by
    intro a
    by_cases hai : a = i
    · subst a
      simp
    by_cases haj : a = j
    · subst a
      simpa only [ite_eq_right (Ne.symm hij), ite_true] using hself
    · simpa only [ite_eq_right hai, ite_eq_right haj] using hinter a hai haj
  intro a b
  have ha := hci a
  have hb := hci b
  split_ifs at ha hb ⊢ <;> subst_vars <;> first | contradiction | omega

/-- Coordinate transposition has the corresponding integral reflection formula on differences. -/
theorem coordinate_swap_difference {α : Type*} [DecidableEq α] (i j : α) (hij : i ≠ j)
    (a b k : α) :
    ((if k = Equiv.swap i j a then 1 else 0) -
      (if k = Equiv.swap i j b then 1 else 0) : ℤ) =
      ((if k = a then 1 else 0) - (if k = b then 1 else 0)) -
        (((if a = i then 1 else 0) - (if a = j then 1 else 0)) -
          ((if b = i then 1 else 0) - (if b = j then 1 else 0))) *
          ((if k = i then 1 else 0) - (if k = j then 1 else 0)) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | contradiction | omega

end Function
