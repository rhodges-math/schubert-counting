module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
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
# Levi Root Span

The positive roots of the root subsystem generated by a set `I` of
simple roots (`Φ_I^+`): positive roots in the nonnegative
integral cone of the simple roots in `I`. A positive root outside `Φ_I^+`
is not in the linear span of the simple roots in `I`, so it is linearly
independent from them. -/

@[expose] public section

noncomputable section

namespace ReductiveGroups

variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N}

/-- `Φ_I^+`: positive roots lying in the nonnegative integral
cone of the simple roots in `I`. -/
def leviPositiveRoots (b : P.Base) (I : Set b.support) : Set ι :=
  {γ | b.IsPos γ ∧ P.root γ ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' I))}

variable [P.IsRootSystem]

/-- A positive root outside `Φ_I^+` is not in the `K`-span of the simple
roots in `I`. -/
theorem LeviRootSpan.notMem_span_of_notMem_leviPositiveRoots (b : P.Base) (I : Set b.support)
    {γ : ι} (hγ : b.IsPos γ) (hn : γ ∉ leviPositiveRoots b I) :
    P.root γ ∉ Submodule.span K (Set.range fun j : I => P.root j.val.val) := by
  classical
  intro hspan
  apply hn
  refine ⟨hγ, ?_⟩
  obtain ⟨f, hf₀, hf₁, hf₂⟩ := b.exists_root_eq_sum_int γ
  have hfpos : 0 < f := by
    refine hf₁.resolve_right ?_
    have h₀ := hγ
    rw [RootPairing.Base.isPos_iff, b.height_eq_sum hf₂] at h₀
    intro hneg
    have : ∑ j ∈ b.support, f j ≤ 0 := Finset.sum_nonpos fun j _ => hneg.le j
    lia
  have hfnn : ∀ j, 0 ≤ f j := fun j => hfpos.le j
  -- coordinates in the simple-root basis
  have hrange : Set.range (fun j : I => P.root j.val.val) = b.toWeightBasis '' I := by
    ext v
    simp [RootPairing.Base.toWeightBasis_apply]
  rw [hrange, Module.Basis.mem_span_image] at hspan
  have hrepr : ∀ j : b.support, b.toWeightBasis.repr (P.root γ) j = (f j : K) := by
    intro j
    have hsum : P.root γ = ∑ k : b.support, (f k : K) • b.toWeightBasis k := by
      rw [hf₂]
      rw [← Finset.sum_coe_sort b.support]
      apply Finset.sum_congr rfl
      intro k _
      rw [RootPairing.Base.toWeightBasis_apply, Int.cast_smul_eq_zsmul]
    rw [hsum, map_sum]
    simp [Finsupp.single_apply]
  have hvanish : ∀ j : b.support, j ∉ I → f j = 0 := by
    intro j hj
    have hnot : j ∉ (b.toWeightBasis.repr (P.root γ)).support := fun h => hj (hspan h)
    rw [Finsupp.notMem_support_iff, hrepr] at hnot
    exact_mod_cast hnot
  rw [hf₂]
  apply AddSubmonoid.sum_mem
  intro j hj
  by_cases hjI : (⟨j, hj⟩ : b.support) ∈ I
  · have hmem : P.root j ∈ P.root '' (Subtype.val '' I) := ⟨j, ⟨⟨j, hj⟩, hjI, rfl⟩, rfl⟩
    rw [← Int.toNat_of_nonneg (hfnn j), natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hmem) _
  · rw [show f j = 0 from hvanish ⟨j, hj⟩ hjI, zero_smul]
    exact AddSubmonoid.zero_mem _

/-- The simple roots in `I` together with a positive root outside `Φ_I^+`
are linearly independent. -/
theorem LinearIndependent.option_of_notMem_leviPositiveRoots
    (b : P.Base) (I : Set b.support) {γ : ι} (hγ : b.IsPos γ)
    (hn : γ ∉ leviPositiveRoots b I) :
    LinearIndependent K (fun o : Option I =>
      Option.casesOn' o (P.root γ) (fun j : I => P.root j.val.val)) := by
  apply LinearIndependent.option
  · have h := b.toWeightBasis.linearIndependent.comp (fun j : I => j.val) Subtype.val_injective
    simpa [Function.comp_def, RootPairing.Base.toWeightBasis_apply] using h
  · exact LeviRootSpan.notMem_span_of_notMem_leviPositiveRoots b I hγ hn

end ReductiveGroups
