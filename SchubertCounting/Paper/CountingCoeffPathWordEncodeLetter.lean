module

public import SchubertCounting.Paper.CountingCoeffPathWordDecode

/-!
# The code letters for specific joins

The block offset records the coefficient. The remainder records the two inverse
copy indices. The terminal block has no coefficient.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (T : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w

/-- A terminal letter for one inverse copy block. -/
def coeffPointTerminalLetter {h d : ℕ} (a b : Fin d) : Fin (coeffPathAlphabet h d) × Bool :=
  coeffPointFactorLetter (Fin.last (h + 1)) a b

/-- A nonterminal letter for one coefficient and one inverse copy block. -/
def coeffPointMoveLetter {h d : ℕ} (f : Option (Fin h)) (a b : Fin d) :
    Fin (coeffPathAlphabet h d) × Bool :=
  coeffPointFactorLetter (Fin.castLE (Nat.le_succ (h + 1)) ((finSuccEquiv h).symm f)) a b

/-- The index of a move letter is below the terminal block. -/
theorem coeffPointMoveLetter_valid (f : Option (Fin h)) (a b : Fin d) :
    letIdx (coeffPointMoveLetter f a b) < coeffPathTerminal h d := by
  rw [coeffPointMoveLetter, coeffPointFactorLetter_index]
  exact coeffPointFactorNumber_lt a b ((finSuccEquiv h).symm f).isLt

/-- A terminal word is a legal path. -/
theorem coeffPointTerminalLetter_valid (a b : Fin d) :
    coeffPathWordLegal h d [coeffPointTerminalLetter (h := h) a b] := by
  change coeffPathWordLegal h d ([] ++ [coeffPointTerminalLetter (h := h) a b])
  rw [coeffPathWordLegal_append, coeffPointTerminalLetter, coeffPointFactorLetter_index]
  exact ⟨Nat.le_add_right _ _, coeffPointFactorNumber_lt a b (Fin.last (h + 1)).isLt, by simp⟩

/-- The terminal letter evaluates to the indicated inverse block. -/
theorem coeffPointTerminalLetter_value (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (a b : Fin d) (reverse : Bool) :
    coeffPointFactorValue T w A (letIdx (coeffPointTerminalLetter (h := h) a b)) hd reverse =
      copyBlock A a b := by
  have ht := (coeffPathWordLegal_append h d [] (coeffPointTerminalLetter (h := h) a b)).mp
    (coeffPointTerminalLetter_valid a b)
  rw [coeffPointFactorValue_terminal T w A _ hd ht.1 ht.2.1 reverse,
    coeffPointTerminalLetter, coeffPointFactorLetter_index]
  have he := coeffPointFactorNumber_copies (Fin.last (h + 1)).val a b hd
  rw [he.1, he.2]

/-- A move letter evaluates to the requested copy block and coefficient. -/
theorem coeffPointMoveLetter_value (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (f : Option (Fin h)) (a b : Fin d) (reverse : Bool) :
    coeffPointFactorValue T w A (letIdx (coeffPointMoveLetter f a b)) hd reverse =
      if reverse then coeffPointPencil T w f * copyBlock A a b
      else copyBlock A a b * coeffPointPencil T w f := by
  let l := coeffPointMoveLetter f a b
  have hm := coeffPointMoveLetter_valid f a b
  let f' := (finSuccEquiv h).symm f
  have hIdx : letIdx l = coeffPointFactorNumber d f'.val a b := by
    simp only [l, f', coeffPointMoveLetter, coeffPointFactorLetter_index]
    rfl
  have hf : coeffPointFactorCoefficient h d (letIdx l) hm = f := calc
    _ = finSuccEquiv h f' := by
      apply congrArg (finSuccEquiv h)
      apply Fin.ext
      change letIdx l / (d * d) = f'.val
      rw [hIdx, coeffPointFactorNumber_div]
    _ = f := Equiv.apply_symm_apply _ _
  rw [coeffPointFactorValue_move T w A _ hd hm, hf, hIdx]
  have he := coeffPointFactorNumber_copies f'.val a b hd
  rw [he.1, he.2]

end Counting
