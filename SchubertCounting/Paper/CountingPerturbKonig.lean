module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
public import Mathlib.Algebra.Order.Monoid.OrderDual
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-!
# Regular bipartite multigraphs split into perfect matchings

The combinatorial step in the proof of the block matching rule. A bipartite multigraph on two
copies of a finite set `ι` is given by its count matrix `c : ι → ι → ℕ`. If every row and every
column sum is `h`, the multigraph is the union of `h` perfect matchings.

* `exists_perm_of_regular`: for `h > 0` some permutation uses only edges present. Any set of
  rows has at least as many neighbours, by counting edges; Hall's theorem then gives a perfect
  matching.
* `exists_perms_of_regular`: remove a perfect matching and repeat.
-/

@[expose] public section

namespace Counting

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Marriage condition by counting edges.** A count matrix with all row and column sums equal
to `h > 0` admits a permutation `τ` with `c i (τ i) ≠ 0` for all `i`. -/
theorem exists_perm_of_regular {h : ℕ} (hh : 0 < h) (c : ι → ι → ℕ)
    (hr : ∀ i, ∑ j, c i j = h) (hc : ∀ j, ∑ i, c i j = h) :
    ∃ τ : Equiv.Perm ι, ∀ i, c i (τ i) ≠ 0 := by
  let t : ι → Finset ι := fun i => univ.filter fun j => c i j ≠ 0
  have hall : ∀ A : Finset ι, #A ≤ #(A.biUnion t) := by
    intro A
    have h1 : ∑ i ∈ A, ∑ j ∈ A.biUnion t, c i j = #A * h := by
      rw [card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [one_mul, ← hr i]
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      by_contra hne
      exact hj (mem_biUnion.2 ⟨i, hi, by simp [t, hne]⟩)
    have h2 : ∑ i ∈ A, ∑ j ∈ A.biUnion t, c i j ≤ #(A.biUnion t) * h := by
      rw [sum_comm, card_eq_sum_ones, sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [one_mul, ← hc j]
      exact sum_le_sum_of_subset (subset_univ _)
    rw [h1] at h2
    exact Nat.le_of_mul_le_mul_right h2 hh
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => ?_⟩
  simpa [t] using hft i

/-- **König's splitting.** A count matrix with all row and column sums equal to `h` is the sum
of the permutation matrices of `h` permutations: `c i j` is the number of `k` with
`ρ k i = j`. -/
theorem exists_perms_of_regular : ∀ (h : ℕ) (c : ι → ι → ℕ),
    (∀ i, ∑ j, c i j = h) → (∀ j, ∑ i, c i j = h) →
    ∃ ρ : Fin h → Equiv.Perm ι, ∀ i j, c i j = #(univ.filter fun k => ρ k i = j)
  | 0, c, hr, _ => by
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have : c i j = 0 := (sum_eq_zero_iff.1 (hr i)) j (mem_univ _)
    simp [this]
  | h + 1, c, hr, hc => by
    obtain ⟨τ, hτ⟩ := exists_perm_of_regular (Nat.succ_pos h) c hr hc
    let c' : ι → ι → ℕ := fun i j => c i j - if τ i = j then 1 else 0
    have hsplit : ∀ i j, c i j = c' i j + if τ i = j then 1 else 0 := by
      intro i j
      simp only [c']
      split_ifs with he
      · have := hτ i; rw [he] at this; omega
      · simp
    have hr' : ∀ i, ∑ j, c' i j = h := by
      intro i
      have e := hr i
      simp_rw [hsplit i, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at e
      omega
    have hc' : ∀ j, ∑ i, c' i j = h := by
      intro j
      have e := hc j
      simp_rw [hsplit _ j, sum_add_distrib, ← Equiv.eq_symm_apply, sum_ite_eq',
        mem_univ, ite_true] at e
      omega
    obtain ⟨ρ, hρ⟩ := exists_perms_of_regular h c' hr' hc'
    refine ⟨Fin.cons τ ρ, fun i j => ?_⟩
    rw [hsplit i j, hρ i j, card_filter, card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

end Counting
