module

public import Mathlib.GroupTheory.Commutator.Basic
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
public import Batteries.Control.Lemmas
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
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Derived Group Words

Balanced derived commutator words, with one index for each leaf. -/

@[expose] public section

namespace ReductiveGroups
open scoped commutatorElement

/-- Leaves of a balanced derived word. There are `2^n` leaves at depth `n`. -/
def DerivedWordIndex : ℕ → Type
  | 0 => PUnit
  | n + 1 => Bool × DerivedWordIndex n

/-- The balanced derived commutator word, with the group commutator convention
`⁅a,b⁆ = a*b*a⁻¹*b⁻¹`. -/
def derivedGroupWord {G : Type*} [Group G] :
    (n : ℕ) → (DerivedWordIndex n → G) → G
  | 0, x => x PUnit.unit
  | n + 1, x =>
      ⁅derivedGroupWord n (fun i => x (false, i)),
        derivedGroupWord n (fun i => x (true, i))⁆

/-- The equality is

```lean
derivedGroupWord 0 x = x PUnit.unit
```
-/
@[simp] theorem derivedGroupWord_zero {G : Type*} [Group G]
    (x : DerivedWordIndex 0 → G) :
    derivedGroupWord 0 x = x PUnit.unit := rfl

/-- The equality is

```lean
derivedGroupWord (n + 1) x =
      ⁅derivedGroupWord n (fun i => x (false, i)),
        derivedGroupWord n (fun i => x (true, i))⁆
```
-/
@[simp] theorem derivedGroupWord_succ {G : Type*} [Group G]
    (n : ℕ) (x : DerivedWordIndex (n + 1) → G) :
    derivedGroupWord (n + 1) x =
      ⁅derivedGroupWord n (fun i => x (false, i)),
        derivedGroupWord n (fun i => x (true, i))⁆ := rfl

/-- The equality is

```lean
f (derivedGroupWord n x) = derivedGroupWord n (fun i => f (x i))
```
-/
theorem derivedGroupWord_map {G H : Type*} [Group G] [Group H]
    (f : G →* H) (n : ℕ) (x : DerivedWordIndex n → G) :
    f (derivedGroupWord n x) = derivedGroupWord n (fun i => f (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [derivedGroupWord_succ, map_commutatorElement, ih]

end ReductiveGroups
