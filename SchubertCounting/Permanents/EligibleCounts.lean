module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic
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
public import Batteries.Tactic.SeqFocus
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-! # Prefix deadlines and the number of eligible jobs

For jobs allowed up to a deadline, every job assigned to a later site was also eligible earlier.
Subtracting the capacities already filled leaves the site's capacity plus the suffix excess.
-/

@[expose] public section

namespace Permanents

open scoped BigOperators

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Eligible deadline jobs minus the capacities of the sites already filled to the right. -/
def eligibleCount (ending capacity : I → ℤ) (site : I) : ℤ :=
  (∑ later, if site ≤ later then ending later else 0) -
    ∑ later, if site < later then capacity later else 0

/-- The eligible count is the local capacity plus the suffix sum of deadline excesses. -/
theorem eligibleCount_eq (capacity excess : I → ℤ) (site : I) :
    eligibleCount (fun later => capacity later + excess later) capacity site =
      capacity site + ∑ later, if site ≤ later then excess later else 0 := by
  unfold eligibleCount
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ later, ((if later = site then capacity site else 0) +
        if site ≤ later then excess later else 0) := by
      apply Finset.sum_congr rfl
      intro later _
      by_cases heq : later = site
      · subst later
        simp
      · by_cases hlt : site < later
        · simp only [hlt.le, hlt, heq, ↓reduceIte, zero_add]
          ring
        · have hle : ¬site ≤ later := fun h => hlt (lt_of_le_of_ne h (Ne.symm heq))
          simp only [hle, hlt, heq, ↓reduceIte, sub_zero, zero_add]
    _ = capacity site + ∑ later, if site ≤ later then excess later else 0 := by
      rw [Finset.sum_add_distrib]
      simp

/-- After the last nonzero excess, a suffix sum is precisely that last excess. -/
theorem suffixExcess_eq_last (excess : I → ℤ) (site : I)
    (hlater : ∀ later, site < later → excess later = 0) :
    (∑ later, if site ≤ later then excess later else 0) = excess site := by
  rw [Finset.sum_eq_single site]
  · simp
  · intro later _ hne
    by_cases hle : site ≤ later
    · simp only [hle, ↓reduceIte, hlater later (lt_of_le_of_ne hle (Ne.symm hne))]
    · simp only [hle, ↓reduceIte]
  · simp

end Permanents
