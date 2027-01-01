module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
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
public import Init.Data.Repr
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FiniteSpan
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.BaseChange
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RepresentationTheory.Submodule
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.TypeStar

/-!
# Left inversions from root signs

The left inversion set consists of roots characterized by positivity of a root and negativity of its
image under `w⁻¹`. We use precisely those signs, with Mathlib's base height and
the Weyl-group action. No inversion set is defined from a word.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- The indices of positive roots sent to negative roots by `w⁻¹`. -/
def leftRootInversionIndices (b : P.Base) (w : P.weylGroup) : Set ι :=
  {i | b.IsPos i ∧ b.height (P.weylGroupToPerm w⁻¹ i) < 0}

/-- the left inversion set, as ordinary sets of root vectors. -/
def leftRootInversions (b : P.Base) (w : P.weylGroup) : Set M :=
  P.root '' leftRootInversionIndices b w

/-- The equivalence is

```lean
b.height i < 0 ↔ ¬ b.IsPos i
```
-/
theorem root_height_neg_iff_not_isPos (b : P.Base) (i : ι) :
    b.height i < 0 ↔ ¬ b.IsPos i := by
  rw [b.isPos_iff', not_le]

/-- The equivalence is

```lean
i ∈ leftRootInversionIndices b w ↔
      b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ i)
```
-/
@[simp]
theorem mem_leftRootInversionIndices (b : P.Base) (w : P.weylGroup) (i : ι) :
    i ∈ leftRootInversionIndices b w ↔
      b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ i) := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [root_height_neg_iff_not_isPos]

/-- The equivalence is

```lean
P.root i ∈ leftRootInversions b w ↔ i ∈ leftRootInversionIndices b w
```
-/
@[simp]
theorem root_mem_leftRootInversions (b : P.Base) (w : P.weylGroup) (i : ι) :
    P.root i ∈ leftRootInversions b w ↔ i ∈ leftRootInversionIndices b w :=
  P.root.injective.mem_set_image

omit [CharZero R] in
/-- The equality is

```lean
P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i) = P.reflectionPerm i
```
-/
theorem weylGroupToPerm_simple (i : ι) :
    P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i) = P.reflectionPerm i := rfl

omit [CharZero R] in
/-- The equality is

```lean
(RootPairing.weylGroup.ofIdx P i)⁻¹ = RootPairing.weylGroup.ofIdx P i
```
-/
@[simp]
theorem weylGroup_simple_inv (i : ι) :
    (RootPairing.weylGroup.ofIdx P i)⁻¹ = RootPairing.weylGroup.ofIdx P i := by
  apply Subtype.ext
  exact RootPairing.Equiv.reflection_inv P i

/-- Negating a root is implemented by its own reflection on the root index. -/
theorem isPos_neg_index_iff (b : P.Base) (i : ι) :
    b.IsPos (P.reflectionPerm i i) ↔ ¬ b.IsPos i :=
  RootPairing.Base.IsPos.neg_iff_not b i

omit [CharZero R] in
/-- The Weyl permutation commutes with root negation. -/
theorem weylGroupToPerm_neg_index (w : P.weylGroup) (i : ι) :
    P.weylGroupToPerm w (P.reflectionPerm i i) =
      P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i) := by
  apply P.root.injective
  calc
    P.root (P.weylGroupToPerm w (P.reflectionPerm i i)) =
        w • P.root (P.reflectionPerm i i) := (P.weylGroup_apply_root _ _).symm
    _ = -(w • P.root i) := by simp
    _ = -P.root (P.weylGroupToPerm w i) := by rw [P.weylGroup_apply_root]
    _ = P.root (P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i)) := by
      simp only [P.root_reflectionPerm, P.reflection_apply_self]

/-- The equality is

```lean
leftRootInversionIndices b 1 = ∅
```
-/
@[simp]
theorem leftRootInversionIndices_one (b : P.Base) : leftRootInversionIndices b 1 = ∅ := by
  ext i
  simp

/-- The equality is

```lean
leftRootInversions b 1 = ∅
```
-/
@[simp]
theorem leftRootInversions_one (b : P.Base) : leftRootInversions b 1 = ∅ := by
  simp [leftRootInversions]

/-- The image of a positive simple root is never already a left inversion.
Thus the new root in the multiplication update is disjoint from the old set. -/
theorem simple_image_notMem_leftRootInversions (b : P.Base) (w : P.weylGroup)
    (i : b.support) : w • P.root i ∉ leftRootInversions b w := by
  rw [P.weylGroup_apply_root, root_mem_leftRootInversions, mem_leftRootInversionIndices]
  simp only [map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  exact fun h => h.2 (b.isPos_of_mem_support i.property)

section SimpleReflectionSigns

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- A simple reflection preserves the sign of every root except its own positive
and negative root. This is derived from Mathlib's positive-root reflection lemma. -/
theorem isPos_reflectionPerm_iff (b : P.Base) {i j : ι} (hi : i ∈ b.support)
    (hji : j ≠ i) (hjnegi : j ≠ P.reflectionPerm i i) :
    b.IsPos (P.reflectionPerm i j) ↔ b.IsPos j := by
  constructor
  · intro h
    have hne : P.reflectionPerm i j ≠ i := by
      intro heq
      apply hjnegi
      simpa using congrArg (P.reflectionPerm i) heq
    simpa using h.reflectionPerm hi hne
  · exact fun h => h.reflectionPerm hi hji

/-- The unique positive root reversed by a simple reflection is its simple root. -/
theorem leftRootInversionIndices_simple (b : P.Base) (i : b.support) :
    leftRootInversionIndices b (RootPairing.weylGroup.ofIdx P i) = {(i : ι)} := by
  ext j
  simp only [mem_leftRootInversionIndices, weylGroup_simple_inv, weylGroupToPerm_simple,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hj, hneg⟩
    by_contra hji
    exact hneg (hj.reflectionPerm i.property hji)
  · rintro rfl
    exact ⟨b.isPos_of_mem_support i.property,
      fun h => (isPos_neg_index_iff b i).mp h (b.isPos_of_mem_support i.property)⟩

/-- Appending a simple reflection adds its positive image to the left inversions.
The hypothesis is a root-sign condition on the Weyl action. -/
theorem leftRootInversionIndices_mul_simple (b : P.Base) (w : P.weylGroup)
    (i : b.support) (hw : b.IsPos (P.weylGroupToPerm w i)) :
    leftRootInversionIndices b (w * RootPairing.weylGroup.ofIdx P i) =
      insert (P.weylGroupToPerm w i) (leftRootInversionIndices b w) := by
  ext j
  by_cases hj : b.IsPos j
  · by_cases hji : j = P.weylGroupToPerm w i
    · subst j
      simp only [Set.mem_insert_iff, true_or, iff_true]
      rw [mem_leftRootInversionIndices]
      refine ⟨hw, ?_⟩
      simp only [mul_inv_rev, weylGroup_simple_inv, map_mul, weylGroupToPerm_simple,
        Equiv.Perm.mul_apply, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      exact fun h => (isPos_neg_index_iff b i).mp h (b.isPos_of_mem_support i.property)
    · have hpre : P.weylGroupToPerm w⁻¹ j ≠ (i : ι) := by
        intro h
        apply hji
        simpa [map_inv] using congrArg (P.weylGroupToPerm w) h
      have hnpre : P.weylGroupToPerm w⁻¹ j ≠ P.reflectionPerm i i := by
        intro h
        have heq : j = P.weylGroupToPerm w (P.reflectionPerm i i) := by
          simpa [map_inv] using congrArg (P.weylGroupToPerm w) h
        have hposNeg : b.IsPos
            (P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i)) := by
          rw [← weylGroupToPerm_neg_index, ← heq]
          exact hj
        exact ((isPos_neg_index_iff b _).mp hposNeg) hw
      simp only [mem_leftRootInversionIndices, mul_inv_rev, weylGroup_simple_inv,
        map_mul, weylGroupToPerm_simple, Equiv.Perm.mul_apply]
      rw [isPos_reflectionPerm_iff b i.property hpre hnpre]
      simp only [Set.mem_insert_iff, hji, false_or, mem_leftRootInversionIndices]
  · have hji : j ≠ P.weylGroupToPerm w i := by
      intro h
      subst j
      exact hj hw
    simp only [mem_leftRootInversionIndices, hj, false_and, Set.mem_insert_iff,
      or_false, hji]

/-- The same update as an equality of ordinary sets of root vectors. -/
theorem leftRootInversions_mul_simple (b : P.Base) (w : P.weylGroup)
    (i : b.support) (hw : b.IsPos (P.weylGroupToPerm w i)) :
    leftRootInversions b (w * RootPairing.weylGroup.ofIdx P i) =
      insert (w • P.root i) (leftRootInversions b w) := by
  change P.root '' leftRootInversionIndices b (w * RootPairing.weylGroup.ofIdx P i) =
    insert (w • P.root i) (P.root '' leftRootInversionIndices b w)
  rw [leftRootInversionIndices_mul_simple b w i hw, Set.image_insert_eq,
    P.weylGroup_apply_root]

end SimpleReflectionSigns

end ReductiveGroups
