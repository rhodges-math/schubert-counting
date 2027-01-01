module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Algebra.Hom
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Matrix Linear Form Extension

Matrix linear forms extend to arbitrary coefficient algebras by an
explicit polynomial in the entries, naturally under algebra maps. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K m n A C : Type*} [CommRing K]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [CommRing A] [Algebra K A] [CommRing C] [Algebra K C]

/-- Evaluate a scalar matrix linear form over a coefficient algebra,
using its fixed coefficients on matrix units. -/
def matrixLinearFormValue (f : Matrix m n K →ₗ[K] K) (M : Matrix m n A) : A :=
  ∑ i, ∑ j, algebraMap K A (f (Matrix.single i j 1)) * M i j

/-- The equality is

```lean
matrixLinearFormValue f M = f M
```
-/
@[simp] theorem matrixLinearFormValue_self
    (f : Matrix m n K →ₗ[K] K) (M : Matrix m n K) :
    matrixLinearFormValue f M = f M := by
  have hs (i : m) (j : n) : Matrix.single i j (M i j) =
      M i j • Matrix.single i j (1 : K) := by
    ext a b
    simp [Matrix.single]
  calc
    matrixLinearFormValue f M = f (∑ i, ∑ j, Matrix.single i j (M i j)) := by
      simp only [matrixLinearFormValue, Algebra.algebraMap_self, RingHom.id_apply,
        map_sum, hs, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _
    _ = f M := congrArg f (Matrix.sum_sum_single M)

/-- Every specialization of coefficient algebras commutes with evaluation
of the same fixed matrix linear form. -/
theorem matrixLinearFormValue_map
    (f : Matrix m n K →ₗ[K] K) (M : Matrix m n A) (φ : A →ₐ[K] C) :
    φ (matrixLinearFormValue f M) = matrixLinearFormValue f (M.map φ) := by
  simp only [matrixLinearFormValue, map_sum, map_mul, AlgHom.commutes, Matrix.map_apply]

end ReductiveGroups
