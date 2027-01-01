module

public import Complexitylib.Encoding.DataEncode
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Common
public import Aesop.Forward.State.Initial
public import Aesop.RuleTac
public import Aesop.Script.Check
public import Aesop.Script.Util
public import Aesop.Search.Expansion.Basic
public import Aesop.Util.EqualUpToIds
public import Aesop.Util.Tactic
public import Aesop.Util.Tactic.Unfold
public import Aesop.Util.UnionFind
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.Array.Basic
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.Expr
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.SavedState
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Tactic.Ext
public import Lean.Elab.Tactic.RCases
public import Lean.Exception
public import Lean.Meta.AppBuilder
public import Lean.Meta.CollectMVars
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Binary encodings of triples of natural-number lists

The encoding is the serialized list of the three lists. Its length is the total length of the
entry encodings plus the enclosing brackets.
-/

@[expose] public section

namespace Encodings

noncomputable section

/-- The bitstring encoding of an input triple `(a, b, c)`: complexitylib's canonical encoding of
the list `[a, b, c]`, natural numbers in binary. -/
def encodeTriple (a b c : List ℕ) : List Bool :=
  Complexity.DataEncode.bitstringEncode [a, b, c]

/-! ### Encoding lengths -/

open Complexity

/-- A serialized list has two brackets in addition to the encodings of its entries. -/
theorem length_bitstringEncode_list {α : Type} [DataEncode α] (l : List α) :
    (DataEncode.bitstringEncode l).length =
      ((l.map fun x => (DataEncode.bitstringEncode x).length).sum) + 2 := by
  rw [DataEncode.bitstringEncode_list]
  simp only [List.length_cons, List.length_append, List.length_flatten, List.map_map]
  rfl

/-- The boolean encoding has length four for true and two for false. -/
theorem length_bitstringEncode_bool (x : Bool) :
    (DataEncode.bitstringEncode x).length = if x then 4 else 2 := by
  cases x <;> simp [DataEncode.bitstringEncode, DataEncode.encode, Data.toBits_l]

/-- The natural-number encoding serializes the boolean encodings of its binary digits. -/
theorem length_bitstringEncode_nat (x : ℕ) :
    (DataEncode.bitstringEncode x).length =
      ((x.bits.map fun b => if b then 4 else 2).sum) + 2 := by
  change (DataEncode.bitstringEncode x.bits).length = _
  rw [length_bitstringEncode_list]
  simp only [length_bitstringEncode_bool]

/-- An encoded natural number uses at least twice its binary size, plus two brackets. -/
theorem size_mul_two_le (x : ℕ) :
    2 * Nat.size x + 2 ≤ (DataEncode.bitstringEncode x).length := by
  rw [length_bitstringEncode_nat, ← Nat.size_eq_bits_len]
  suffices h : ∀ l : List Bool, 2 * l.length ≤ (l.map fun b => if b then 4 else 2).sum by
    have := h x.bits
    omega
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split_ifs <;> omega

/-- A serialized triple adds eight brackets to the encodings of all natural-number entries. -/
theorem length_encodeTriple (a b c : List ℕ) :
    (encodeTriple a b c).length =
      ((a ++ b ++ c).map fun x => (DataEncode.bitstringEncode x).length).sum + 8 := by
  rw [encodeTriple, length_bitstringEncode_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    length_bitstringEncode_list, List.map_append, List.sum_append]
  omega

end

end Encodings
