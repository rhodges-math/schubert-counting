module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Uniqueness of tangent lifts by counting dimensions

The tangent map `(v₁, v₂) ↦ v₁ - g_* v₂` at a solution is an isomorphism because both sides have
dimension `ℓ(w)`. The linear algebra behind every such step is `eq_of_mem_of_finrank_le`:
let `S ⊆ Ξ × Λ` be the space of pairs (chart directions, target directions) solving a
linearized equation, such that every target direction has a solution, and such that the
solutions with zero chart directions are detected by a linear map `θ` to a space `Θ` (a
stabilizer). If `dim Ξ + dim Θ ≤ dim Λ`, the solution over each target direction is unique.
-/

@[expose] public section

namespace Counting

open Module

/-- **Uniqueness of solutions by dimension.** If every `ν ∈ Λ` has a solution `(ξ, ν) ∈ S`,
the map `θ` is injective on the solutions with `ξ = 0`, and `dim Ξ + dim Θ ≤ dim Λ`, then the
solution over each `ν` is unique. -/
theorem eq_of_mem_of_finrank_le {K Ξ Λ Θ : Type*} [Field K] [AddCommGroup Ξ] [Module K Ξ]
    [AddCommGroup Λ] [Module K Λ] [AddCommGroup Θ] [Module K Θ] [FiniteDimensional K Ξ]
    [FiniteDimensional K Λ] [FiniteDimensional K Θ] (S : Submodule K (Ξ × Λ))
    (hsurj : ∀ ν, ∃ ξ, (ξ, ν) ∈ S) (θ : Ξ × Λ →ₗ[K] Θ)
    (hinj : ∀ s ∈ S, s.1 = 0 → θ s = 0 → s = 0)
    (hdim : finrank K Ξ + finrank K Θ ≤ finrank K Λ) {ξ ξ' : Ξ} {ν : Λ}
    (h : (ξ, ν) ∈ S) (h' : (ξ', ν) ∈ S) : ξ = ξ' := by
  set ψ : S →ₗ[K] Ξ × Θ := (LinearMap.prod (LinearMap.fst K Ξ Λ) θ).comp S.subtype
  set π : S →ₗ[K] Λ := (LinearMap.snd K Ξ Λ).comp S.subtype
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro s hs
    have e := Prod.ext_iff.1 (show ψ s = 0 from hs)
    exact Subtype.ext (hinj s.1 s.2 e.1 e.2)
  have hπ : Function.Surjective π := fun ν => by
    obtain ⟨ξ, hξ⟩ := hsurj ν
    exact ⟨⟨(ξ, ν), hξ⟩, rfl⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective hψ
  have h2 := LinearMap.finrank_range_le π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top] at h2
  rw [finrank_prod] at h1
  have heq : finrank K S = finrank K Λ := le_antisymm (h1.trans hdim) h2
  have hπi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hπ
  have e : (⟨(ξ, ν), h⟩ : S) = ⟨(ξ', ν), h'⟩ := hπi rfl
  exact congrArg (fun s : S => s.1.1) e

/-- The dimension of a space of lists of `h × h` blocks. -/
theorem finrank_fun_blocks (K ι : Type*) [Field K] [Fintype ι] (h : ℕ) :
    finrank K (ι → Matrix (Fin h) (Fin h) K) = Fintype.card ι * (h * h) := by
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_matrix,
    Fintype.card_fin, finrank_self, mul_one]

end Counting
