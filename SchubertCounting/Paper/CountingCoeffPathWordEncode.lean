module

public import SchubertCounting.Paper.CountingCoeffPathWordEncodeLetter

/-!
# Encoding every affine path as a legal word

The word length is one plus the number of joins. Encoding does not depend on
the entries of the coefficient matrices or the inverse point.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (T : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w
local notation "Alphabet" => coeffPathAlphabet h d

/-- A mathematical column path has a legal word in column order. -/
theorem coeffPointWordValue_column_path (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (a b : Fin d) (es : List (Option (Fin h) × Fin d × Fin d)) :
    ∃ p : Word (Fin Alphabet), coeffPathWordLegal h d p ∧ p.length = es.length + 1 ∧
      coeffPointWordValue T w A hd p false = affinePath (coeffPointPencil T w) A a es b := by
  induction es generalizing a with
  | nil =>
    refine ⟨[coeffPointTerminalLetter a b], coeffPointTerminalLetter_valid a b, rfl, ?_⟩
    simpa [coeffPointWordValue, affinePath] using coeffPointTerminalLetter_value T w A hd a b false
  | cons e es ih =>
    obtain ⟨p, hp, hLen, hVal⟩ := ih e.2.2
    have hNonempty : p ≠ [] := by intro he; simp [he] at hLen
    let l := coeffPointMoveLetter e.1 a e.2.1
    refine ⟨l :: p, (coeffPathWordLegal_cons h d p l hNonempty).2
      ⟨coeffPointMoveLetter_valid e.1 a e.2.1, hp⟩, ?_, ?_⟩
    · exact congrArg (· + 1) hLen
    · rw [coeffPointWordValue_cons_column, hVal,
        coeffPointMoveLetter_value T w A hd e.1 a e.2.1 false]
      rfl

/-- A mathematical row path has a legal word in reverse factor order. -/
theorem coeffPointWordValue_row_path (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (a b : Fin d) (es : List (Option (Fin h) × Fin d × Fin d)) :
    ∃ p : Word (Fin Alphabet), coeffPathWordLegal h d p ∧ p.length = es.length + 1 ∧
      coeffPointWordValue T w A hd p true = affinePath (coeffPointPencil T w) A a es b := by
  induction es using List.reverseRecOn generalizing b with
  | nil =>
    refine ⟨[coeffPointTerminalLetter a b], coeffPointTerminalLetter_valid a b, rfl, ?_⟩
    simpa [coeffPointWordValue, affinePath] using coeffPointTerminalLetter_value T w A hd a b true
  | append_singleton es e ih =>
    rcases e with ⟨f, b', a'⟩
    obtain ⟨p, hp, hLen, hVal⟩ := ih b'
    have hNonempty : p ≠ [] := by intro he; simp [he] at hLen
    let l := coeffPointMoveLetter f a' b
    refine ⟨l :: p, (coeffPathWordLegal_cons h d p l hNonempty).2
      ⟨coeffPointMoveLetter_valid f a' b, hp⟩, ?_, ?_⟩
    · simpa only [List.length_cons, List.length_append, List.length_singleton,
        List.length_nil] using congrArg (· + 1) hLen
    · rw [coeffPointWordValue_cons_row, hVal, coeffPointMoveLetter_value T w A hd f a' b true]
      change affinePath (coeffPointPencil T w) A a es b' *
        (coeffPointPencil T w f * copyBlock A a' b) =
        affinePath (coeffPointPencil T w) A a (es ++ [(f, b', a')]) b
      rw [affinePath_join, affinePath, Matrix.mul_assoc]

end Counting
