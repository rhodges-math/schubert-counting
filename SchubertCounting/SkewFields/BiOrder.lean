module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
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
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-! # Well-ordered sets in a group with a two-sided invariant order

Let `G` be a group with a total order invariant under multiplication on both sides.
This file proves the facts about well-ordered subsets of `G` behind the Malcev–Neumann series:

* the product `s * t` of two well-ordered sets is well ordered (`SkewFields.isPWO_mul`);
* every element has only finitely many factorizations `x * y` with `x ∈ s`, `y ∈ t`
  (`SkewFields.finite_factorizations`);
* if `s` is well ordered and lies strictly above `1`, the products of finite lists from `s` form
  a well-ordered set (`SkewFields.isPWO_listProds`), and each element is the product of only
  finitely many such lists (`SkewFields.finite_lengths_of_prod_eq`).

The last two use Higman's lemma in the form of Mathlib's
`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`: in any infinite sequence of
lists some earlier list embeds as a subsequence of a later one with entries weakly increased.
-/

@[expose] public section

namespace SkewFields

open Set Pointwise

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- The product of two well-ordered sets is well ordered. -/
theorem isPWO_mul {s t : Set G} (hs : s.IsPWO) (ht : t.IsPWO) : (s * t).IsPWO := by
  rw [← image_mul_prod]
  exact (hs.prod ht).image_of_monotone (fun p q h => mul_le_mul' h.1 h.2)

/-- Each element of `G` has only finitely many factorizations `x * y` with `x ∈ s` and `y ∈ t`,
for well-ordered sets `s` and `t`: the first factors form a finite set. -/
theorem finite_factorizations {s t : Set G} (hs : s.IsPWO) (ht : t.IsPWO) (a : G) :
    {x | x ∈ s ∧ x⁻¹ * a ∈ t}.Finite := by
  by_contra hinf
  set f := (Set.Infinite.natEmbedding _ hinf)
  obtain ⟨m, n, hmn, hle⟩ := hs.prod ht (fun n => ⟨((f n : G), (f n : G)⁻¹ * a), (f n).2⟩)
  have h₁ : (f m : G) ≤ f n := hle.1
  have h₂ : (f m : G)⁻¹ * a ≤ (f n : G)⁻¹ * a := hle.2
  have heq : (f m : G) = f n := by
    rcases h₁.lt_or_eq with h | h
    · exact absurd h₂ (not_le.mpr (mul_lt_mul_left (inv_lt_inv_iff.mpr h) a))
    · exact h
  exact hmn.ne (f.injective (Subtype.ext heq))

/-- Monotonicity of list products under Higman's embedding, for entries at least `1`. -/
theorem prod_le_prod_of_sublistForall₂ {l₁ l₂ : List G}
    (h : List.SublistForall₂ (· ≤ ·) l₁ l₂) (h₂ : ∀ x ∈ l₂, 1 ≤ x) : l₁.prod ≤ l₂.prod := by
  induction h with
  | nil => simpa using List.one_le_prod_of_one_le h₂
  | @cons a₁ a₂ l₁ l₂ ha _ ih =>
    simp only [List.prod_cons]
    exact mul_le_mul' ha (ih fun x hx => h₂ x (List.mem_cons_of_mem _ hx))
  | @cons_right a _ _ _ ih =>
    rw [List.prod_cons]
    exact (ih fun x hx => h₂ x (List.mem_cons_of_mem _ hx)).trans
      (le_mul_of_one_le_left' (h₂ a List.mem_cons_self))

/-- Strict monotonicity of list products under a proper Higman embedding, for entries strictly
above `1`: an insertion or a strict increase makes the product strictly larger. -/
theorem prod_lt_prod_of_sublistForall₂ {l₁ l₂ : List G}
    (h : List.SublistForall₂ (· ≤ ·) l₁ l₂) (h₂ : ∀ x ∈ l₂, 1 < x) (hne : l₁ ≠ l₂) :
    l₁.prod < l₂.prod := by
  induction h with
  | @nil l =>
    cases l with
    | nil => exact absurd rfl hne
    | cons a l =>
      rw [List.prod_nil, List.prod_cons]
      exact (h₂ a List.mem_cons_self).trans_le (le_mul_of_one_le_right'
        (List.one_le_prod_of_one_le fun x hx => (h₂ x (List.mem_cons_of_mem _ hx)).le))
  | @cons a₁ a₂ l₁ l₂ ha hl ih =>
    simp only [List.prod_cons]
    have h₂' : ∀ x ∈ l₂, 1 < x := fun x hx => h₂ x (List.mem_cons_of_mem _ hx)
    by_cases hl' : l₁ = l₂
    · subst hl'
      have : a₁ ≠ a₂ := fun h => hne (by rw [h])
      exact mul_lt_mul_left (ha.lt_of_ne this) _
    · exact mul_lt_mul_of_le_of_lt ha (ih h₂' hl')
  | @cons_right a _ _ hl ih =>
    rw [List.prod_cons]
    exact (prod_le_prod_of_sublistForall₂ hl fun x hx =>
      (h₂ x (List.mem_cons_of_mem _ hx)).le).trans_lt
      (lt_mul_of_one_lt_left' _ (h₂ a List.mem_cons_self))

/-- The products of lists of length `j` with entries in `s`. -/
def listProds (s : Set G) (j : ℕ) : Set G :=
  {g | ∃ l : List G, l.length = j ∧ (∀ x ∈ l, x ∈ s) ∧ l.prod = g}

/-- If `s` is well ordered and lies above `1`, all products of finite lists from `s` form a
well-ordered set. -/
theorem isPWO_listProds {s : Set G} (hs : s.IsPWO) (h1 : ∀ x ∈ s, 1 ≤ x) :
    (⋃ j, listProds s j).IsPWO := by
  have hl := hs.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
  have himg := hl.image_of_monotone_on (f := List.prod) (r' := (· ≤ ·))
    (fun l₁ _ l₂ hl₂ h => prod_le_prod_of_sublistForall₂ h fun x hx => h1 x (hl₂ x hx))
  refine himg.mono ?_
  rintro g ⟨_, ⟨j, rfl⟩, l, -, hl, rfl⟩
  exact ⟨l, hl, rfl⟩

/-- If `s` is well ordered and lies strictly above `1`, each element is a product of lists from
`s` of only finitely many lengths (indeed of only finitely many lists). -/
theorem finite_lengths_of_prod_eq {s : Set G} (hs : s.IsPWO) (h1 : ∀ x ∈ s, 1 < x) (a : G) :
    {j | a ∈ listProds s j}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have hc : ∀ n, ∃ l : List G, l.length = e n ∧ (∀ x ∈ l, x ∈ s) ∧ l.prod = a :=
    fun n => (e n).2
  choose L hlen hmem hprod using hc
  have hl := hs.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
  obtain ⟨m, n, hmn, hle⟩ := hl (fun n => ⟨L n, hmem n⟩)
  have hne : L m ≠ L n := by
    intro h
    have : (e m : ℕ) = e n := by rw [← hlen, ← hlen, h]
    exact hmn.ne (e.injective (Subtype.ext this))
  have := prod_lt_prod_of_sublistForall₂ hle (fun x hx => h1 x (hmem n x hx)) hne
  rw [hprod, hprod] at this
  exact lt_irrefl _ this

end SkewFields
