module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Sigma.Basic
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
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Tactic.Ext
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
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Tactic.TypeStar

/-! # Restricting a bijection to its blocks -/

@[expose] public section

namespace Permanents

variable {Z E : Type*} {P S R : Z → Type*}

/-- The image in the block `S z` of an element of `R z` under a block-preserving bijection. -/
def fiberValue (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) (x : R z) : S z :=
  cast (congrArg S (h ⟨z, x⟩)) (f ⟨z, x⟩).2

private theorem fiberValue_mk (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) (x : R z) :
    (⟨z, fiberValue f h z x⟩ : Sigma S) = f ⟨z, x⟩ := by
  have hz := h ⟨z, x⟩
  change (⟨z, cast (congrArg S hz) (f ⟨z, x⟩).2⟩ : Sigma S) = f ⟨z, x⟩
  revert hz
  generalize f ⟨z, x⟩ = y
  rcases y with ⟨i, y⟩
  intro hi
  change i = z at hi
  subst i
  rfl

/-- A bijection preserving each block restricts to a bijection on that block. -/
noncomputable def blockFiberEquiv (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) : R z ≃ S z :=
  Equiv.ofBijective (fiberValue f h z) (by
    constructor
    · intro x y hxy
      have hf := (fiberValue_mk f h z x).symm.trans
        ((congrArg (Sigma.mk z) hxy).trans (fiberValue_mk f h z y))
      exact eq_of_heq (Sigma.mk.inj_iff.mp (f.injective hf)).2
    · intro y
      obtain ⟨⟨i, x⟩, hx⟩ := f.surjective ⟨z, y⟩
      have hi : i = z := (h ⟨i, x⟩).symm.trans (congrArg Sigma.fst hx)
      subst i
      exact ⟨x, eq_of_heq (Sigma.mk.inj_iff.mp ((fiberValue_mk f h z x).trans hx)).2⟩)

/-- The image of a row under the restricted bijection is its unchanged global image. -/
theorem blockFiberEquiv_mk (f : (Σ z, R z) ≃ Σ z, S z)
    (h : ∀ x, (f x).1 = x.1) (z : Z) (x : R z) :
    (⟨z, blockFiberEquiv f h z x⟩ : Sigma S) = f ⟨z, x⟩ :=
  fiberValue_mk f h z x

end Permanents
