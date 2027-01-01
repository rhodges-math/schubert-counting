module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.NoncommRing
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Square Zero Commutator

The exact associative-ring calculation for commutators of
infinitesimal elements with disjoint square-zero parameters. -/

@[expose] public section

namespace ReductiveGroups
open scoped commutatorElement

variable {A : Type*} [Ring A]

/-- The unit 1+u, with inverse 1-u, when u squared is zero. -/
def squareZeroUnit (u : A) (hu : u * u = 0) : Aˣ where
  val := 1 + u
  inv := 1 - u
  val_inv := by
    simp only [mul_sub, add_mul, mul_one, one_mul, hu, add_zero]
    abel
  inv_val := by
    simp only [sub_mul, mul_add, mul_one, one_mul, hu]
    abel

/-- The equality is

```lean
(squareZeroUnit u hu : A) = 1 + u
```
-/
@[simp] theorem squareZeroUnit_val (u : A) (hu : u * u = 0) :
    (squareZeroUnit u hu : A) = 1 + u := rfl

/-- The equality is

```lean
(((squareZeroUnit u hu)⁻¹ : Aˣ) : A) = 1 - u
```
-/
@[simp] theorem squareZeroUnit_inv_val (u : A) (hu : u * u = 0) :
    (((squareZeroUnit u hu)⁻¹ : Aˣ) : A) = 1 - u := rfl

/-- The additional mixed-cubic hypotheses follow for disjoint square-zero
parameter blocks. Square-zero of u and v alone would not suffice. -/
theorem squareZeroUnit_commutator_val
    (u v : A) (hu : u * u = 0) (hv : v * v = 0)
    (huvu : u * v * u = 0) (hvuv : v * u * v = 0) :
    ((⁅squareZeroUnit u hu, squareZeroUnit v hv⁆ : Aˣ) : A) =
      1 + (u * v - v * u) := by
  change (1 + u) * (1 + v) * (1 - u) * (1 - v) = 1 + (u * v - v * u)
  calc
    _ = 1 + (u * v - v * u) - u * u - v * v - u * v * u -
        u * (v * v) + (u * u) * v + v * u * v + (u * v * u) * v := by
          noncomm_ring
    _ = _ := by rw [hu, hv, huvu, hvuv]; simp

end ReductiveGroups
