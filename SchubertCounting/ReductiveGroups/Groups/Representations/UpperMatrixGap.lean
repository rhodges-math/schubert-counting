module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Upper Matrix Gap

The upper-diagonal filtration of square matrices. Products add gaps;
the additive commutator of upper triangular matrices has positive gap. -/

@[expose] public section

namespace ReductiveGroups
variable {R : Type*} [CommRing R] {n : ℕ}

/-- All entries less than `d` places above the diagonal vanish. -/
def matrixUpperGap (d : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j.val < i.val + d → A i j = 0

/-- For these parameters,

```lean
matrixUpperGap d A
```
-/
theorem matrixUpperGap_mono {d e : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (h : matrixUpperGap e A) (hde : d ≤ e) : matrixUpperGap d A := by
  intro i j hij
  exact h i j (by omega)

/-- For these parameters,

```lean
matrixUpperGap d (A - B)
```
-/
theorem matrixUpperGap_sub {d : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : matrixUpperGap d A) (hB : matrixUpperGap d B) : matrixUpperGap d (A - B) := by
  intro i j hij
  simp only [Matrix.sub_apply, hA i j hij, hB i j hij, sub_self]

/-- For these parameters,

```lean
matrixUpperGap (d + e) (A * B)
```
-/
theorem matrixUpperGap_mul {d e : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : matrixUpperGap d A) (hB : matrixUpperGap e B) :
    matrixUpperGap (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + d
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

/-- The equality is

```lean
(A * B) i i = A i i * B i i
```
-/
theorem upperMatrix_mul_diag {A B : Matrix (Fin n) (Fin n) R}
    (hA : matrixUpperGap 0 A) (hB : matrixUpperGap 0 B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hki
    by_cases hk : k.val < i.val
    · rw [hA i k (by omega), zero_mul]
    · have hik : i.val < k.val := by
        have : k.val ≠ i.val := fun h => hki (Fin.ext h)
        omega
      rw [hB k i (by omega), mul_zero]
  · simp

/-- For these parameters,

```lean
matrixUpperGap 1 (A * B - B * A)
```
-/
theorem matrixUpperGap_additive_commutator {A B : Matrix (Fin n) (Fin n) R}
    (hA : matrixUpperGap 0 A) (hB : matrixUpperGap 0 B) :
    matrixUpperGap 1 (A * B - B * A) := by
  intro i j hij
  by_cases hji : j = i
  · subst j
    simp only [Matrix.sub_apply, upperMatrix_mul_diag hA hB,
      upperMatrix_mul_diag hB hA, mul_comm (A i i) (B i i), sub_self]
  · have hj : j.val < i.val := by
      have : j.val ≠ i.val := fun h => hji (Fin.ext h)
      omega
    exact matrixUpperGap_sub (matrixUpperGap_mul hA hB)
      (matrixUpperGap_mul hB hA) i j (by omega)

/-- The equality is

```lean
A = 0
```
-/
theorem matrixUpperGap_eq_zero {d : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (h : matrixUpperGap d A) (hnd : n ≤ d) : A = 0 := by
  ext i j
  exact h i j (by have := j.isLt; omega)

end ReductiveGroups
