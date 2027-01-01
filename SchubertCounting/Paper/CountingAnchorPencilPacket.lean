module

public import SchubertCounting.Paper.CountingFixedJoinScalarPublic

/-!
# Reading the answers of Theorem 6.12

The answers of Theorem 6.12 for a list of rows are stored one row after the other, each as a
finiteness flag and a signed word. Here we read the answer for one row, and we restate
Theorem 6.12 for letter counts given up to equality.
-/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields

/-- Blocks of a concatenation of strings of a common length. -/
theorem blockOf_list_flatMap {α : Type*} {W : ℕ} {f : α → List Bool}
    (hf : ∀ x, (f x).length = W) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), blockOf W (l.flatMap f) i = f l[i]
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: xs, 0, _ => by
    simp only [blockOf, List.flatMap_cons, zero_mul, List.drop_zero, List.getElem_cons_zero]
    rw [List.append_assoc, List.take_left' (hf x)]
  | x :: xs, i + 1, h => by
    have ih := blockOf_list_flatMap hf xs i (by simpa using h)
    rw [List.flatMap_cons, List.getElem_cons_succ, ← ih]
    unfold blockOf
    rw [show (i + 1) * W = W + i * W by ring, ← List.drop_drop, List.drop_left' (hf x)]

/-- The answer for the row with number `p`. -/
theorem blockOf_ordersCode (U : ℕ) (orders : List (WithTop ℤ)) {p : ℕ}
    (hp : p < orders.length) :
    blockOf (U + 2) ((productScalarOrdersCode U (some orders)).drop 1) p =
      productScalarRowCode U (some orders[p]) := by
  rw [productScalarOrdersCode, List.singleton_append, List.drop_one, List.tail_cons]
  refine blockOf_list_flatMap (fun d => ?_) orders p hp
  rcases d with _ | d <;> simp [productScalarRowCode]

/-- The flag of an answer says whether the order is finite. -/
theorem rowCode_flag (U : ℕ) (o : WithTop ℤ) :
    (productScalarRowCode U (some o))[1]?.getD false = true ↔ o ≠ ⊤ := by
  rcases o with _ | d
  · simp [productScalarRowCode]
    rfl
  · simp [productScalarRowCode]
    exact WithTop.coe_ne_top

/-- The word of a finite answer is its order. -/
theorem rowCode_word (U : ℕ) {d : ℤ} (hd : Fits U d) :
    wordInt ((productScalarRowCode U (some (d : WithTop ℤ))).drop 2) = d := by
  change wordInt (([true, true] ++ word U d).drop 2) = d
  have h2 : ([true, true] ++ word U d).drop 2 = word U d := rfl
  rw [h2, wordInt_word hd]

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

end

end Counting.FixedJoin
