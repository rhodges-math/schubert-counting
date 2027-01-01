module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Letters, adjacent transpositions and the insertion word

Permutations of `{0, …, n - 1}` are written in one-line notation and multiplied by composition,
so that right multiplication by the adjacent transposition `s_i` exchanges the letters in
positions `i` and `i + 1`. A letter of a word is an index `i : Fin (n - 1)`.

The insertion reduced word of `a` (§2.4) inserts `1, …, n - 1` in turn, beginning with `0`. The
letter `j` has position `insertPos a j` in the restriction of `a` to `{0, …, j}`, the number of
smaller letters before it, and its insertion appends `s_{j-1} ⋯ s_i` with `i = insertPos a j`
(`insertionBlock`). This file also computes the product of such a descending block
(`descBlock_prod_apply`): it carries position `i` to `j` and shifts `i + 1, …, j` down by one.
-/

@[expose] public section

namespace Counting

variable {n : ℕ}

/-- The left position `i` of the letter `i`. -/
def letterLeft (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The right position `i + 1` of the letter `i`. -/
def letterRight (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

/-- The adjacent transposition `s_i`, exchanging `i` and `i + 1`. -/
def adjSwap (i : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap (letterLeft i) (letterRight i)

/-- The product `s_{i_1} ⋯ s_{i_k}` of a word. -/
def wordPerm (word : List (Fin (n - 1))) : Equiv.Perm (Fin n) := (word.map adjSwap).prod

/-- The product of a concatenation is the product of the products. -/
theorem wordPerm_append (u v : List (Fin (n - 1))) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm]

/-- The product of a one-letter word. -/
theorem wordPerm_singleton (i : Fin (n - 1)) : wordPerm [i] = adjSwap i := by
  simp [wordPerm]

/-- The descending block `s_{j-1} s_{j-2} ⋯ s_{j-c}` of `c ≤ j` letters. -/
def descBlock (j : Fin n) (c : ℕ) (hc : c ≤ j.val) : List (Fin (n - 1)) :=
  List.ofFn fun t : Fin c => ⟨j.val - 1 - t.val, by omega⟩

/-- A descending block has `c` letters. -/
theorem length_descBlock (j : Fin n) (c : ℕ) (hc : c ≤ j.val) :
    (descBlock j c hc).length = c := by
  simp [descBlock]

/-- The product of a descending block `s_{j-1} ⋯ s_i`, with `i = j - c`, carries `i` to `j`,
shifts `i + 1, …, j` down by one and fixes everything else. -/
theorem descBlock_prod_apply (j : Fin n) (c : ℕ) (hc : c ≤ j.val) (x : Fin n) :
    (wordPerm (descBlock j c hc) x).val =
      if x.val = j.val - c then j.val
      else if j.val - c < x.val ∧ x.val ≤ j.val then x.val - 1 else x.val := by
  induction c generalizing x with
  | zero =>
    simp only [descBlock, List.ofFn_zero, wordPerm, List.map_nil, List.prod_nil,
      Equiv.Perm.coe_one, id_eq, Nat.sub_zero]
    split_ifs <;> omega
  | succ c ih =>
    have hblock : descBlock j (c + 1) hc =
        descBlock j c (by omega) ++ [⟨j.val - 1 - c, by omega⟩] := by
      simp only [descBlock, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
        Fin.val_last]
    rw [hblock, wordPerm_append, wordPerm_singleton, Equiv.Perm.mul_apply, ih]
    simp only [adjSwap, letterLeft, letterRight, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

/-- The position of the letter `j` in the restriction of `a` to `{0, …, j}`: the number of
smaller letters to its left. -/
def insertPos (a : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun y : Fin n => y.val < j.val ∧ a.symm y < a.symm j).card

/-- The insertion position of `j` is at most `j`. -/
theorem insertPos_le (a : Equiv.Perm (Fin n)) (j : Fin n) : insertPos a j ≤ j.val := by
  calc insertPos a j ≤ (Finset.univ.filter fun y : Fin n => y.val < j.val).card :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)
    _ = min n j.val := Fin.card_filter_val_lt
    _ ≤ j.val := min_le_right _ _

/-- The block `s_{j-1} ⋯ s_i` appended at the insertion of `j`, with `i = insertPos a j`. -/
def insertionBlock (a : Equiv.Perm (Fin n)) (j : Fin n) : List (Fin (n - 1)) :=
  descBlock j (j.val - insertPos a j) (Nat.sub_le _ _)

/-- The insertion word after inserting the letters below `m`. -/
def insertionWordUpTo (a : Equiv.Perm (Fin n)) (m : ℕ) : List (Fin (n - 1)) :=
  (List.range m).flatMap fun j => if h : j < n then insertionBlock a ⟨j, h⟩ else []

/-- **The insertion reduced word** of `a` (§2.4): insert `1, …, n - 1` in turn, appending
`s_{j-1} ⋯ s_i` when `j` is inserted in position `i`. -/
def insertionWord (a : Equiv.Perm (Fin n)) : List (Fin (n - 1)) := insertionWordUpTo a n

/-- Inserting one more letter appends its block. -/
theorem insertionWordUpTo_succ (a : Equiv.Perm (Fin n)) (m : ℕ) (hm : m < n) :
    insertionWordUpTo a (m + 1) = insertionWordUpTo a m ++ insertionBlock a ⟨m, hm⟩ := by
  simp [insertionWordUpTo, List.range_succ, hm]

end Counting
