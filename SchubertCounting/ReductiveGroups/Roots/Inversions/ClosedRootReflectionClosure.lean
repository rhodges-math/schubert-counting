module

public import Mathlib.LinearAlgebra.RootSystem.Chain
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
# Closed Root Reflection Closure

A closed asymmetric root subset contains the reflection of each member
whose pairing with a fixed member is negative. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open RootPairing

universe u v w₁ w₂
variable {ι : Type u} {R : Type v} {M : Type w₁} {N : Type w₂}
  [Finite ι] [AddCommGroup M] [AddCommGroup N]
  [Field R] [CharZero R] [Module R M] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]

/-- If a root subset is closed under root sums and excludes opposite pairs,
reflection in one of its roots preserves its negative-pairing members. -/
theorem ClosedRootReflectionClosure.root_reflection_mem_of_pairing_neg
    (s : Set ι)
    (hopp : ∀ i ∈ s, ∀ j ∈ s, P.root i ≠ -P.root j)
    (hclosed : ∀ i ∈ s, ∀ j ∈ s, ∀ k, P.root k = P.root i + P.root j → k ∈ s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hneg : P.pairingIn ℤ j i < 0) : P.reflectionPerm i j ∈ s := by
  classical
  have hij : i ≠ j := by
    intro heq
    subst j
    simp at hneg
  have hnotopp : P.root i ≠ -P.root j := hopp i hi j hj
  have hlin : LinearIndependent R ![P.root i, P.root j] :=
    RootPairing.IsReduced.linearIndependent P hij hnotopp
  have htop : -P.pairingIn ℤ j i ≤ (P.chainTopCoeff i j : ℤ) := by
    have hchain := P.chainTopCoeff_sub_chainBotCoeff hlin
    omega
  have hstep (k : ℕ) (hk : k ≤ P.chainTopCoeff i j) :
      ∃ j' ∈ s, P.root j' = P.root j + k • P.root i := by
    induction k with
    | zero => exact ⟨j, hj, by simp⟩
    | succ k ih =>
      have hk' : k ≤ P.chainTopCoeff i j := by omega
      obtain ⟨j', hj', heq⟩ := ih hk'
      have hrange : P.root j + (k + 1) • P.root i ∈ Set.range P.root :=
        (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hlin).mpr hk
      obtain ⟨j'', hj''⟩ := hrange
      refine ⟨j'', hclosed j' hj' i hi j'' ?_, hj''⟩
      rw [hj'', heq]
      simp only [succ_nsmul]
      abel
  let k := (-P.pairingIn ℤ j i).toNat
  have hk : k ≤ P.chainTopCoeff i j := by
    have hkn : (k : ℤ) = -P.pairingIn ℤ j i := Int.toNat_of_nonneg (by omega)
    omega
  obtain ⟨j', hj', heq⟩ := hstep k hk
  have href : P.root (P.reflectionPerm i j) = P.root j + k • P.root i := by
    have hkn : (k : ℤ) = -P.pairingIn ℤ j i := Int.toNat_of_nonneg (by omega)
    rw [P.root_reflectionPerm, P.reflection_apply_root]
    rw [← P.algebraMap_pairingIn ℤ]
    simpa [sub_eq_add_neg, ← neg_smul, ← map_neg, Nat.cast_smul_eq_nsmul] using
      congrArg (fun z : R => z • P.root i) (show (-(P.pairingIn ℤ j i : ℤ) : R) = (k : R) by
        exact_mod_cast hkn.symm)
  have : P.reflectionPerm i j = j' := P.root.injective (href.trans heq.symm)
  simpa [this] using hj'

end ReductiveGroups
