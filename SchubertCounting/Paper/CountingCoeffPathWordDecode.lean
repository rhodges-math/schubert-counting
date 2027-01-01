module

public import SchubertCounting.Paper.CountingCoeffPathColumnValue
public import SchubertCounting.Paper.CountingCoeffPathFactorIndex
public import SchubertCounting.Paper.CountingCoeffPathWordLegal
public import SchubertCounting.Paper.CountingCoeffPathProjection

/-!
# Legal numbered words give mathematical paths

A column word introduces its joins from left to right. A row word introduces
its joins from right to left. In both cases there is one fewer join than factors.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (T : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w
local notation "Alphabet" => coeffPathAlphabet h d
local notation "Path" => CoeffPathIndex (Option (Fin h)) (Fin d)

/-- Prepending a factor multiplies the column product on the left. -/
theorem coeffPointWordValue_cons_column (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (l : Fin Alphabet × Bool) (p : Word (Fin Alphabet)) :
    coeffPointWordValue T w A hd (l :: p) false =
      coeffPointFactorValue T w A (letIdx l) hd false * coeffPointWordValue T w A hd p false := rfl

/-- Prepending a factor multiplies the reversed row product on the right. -/
theorem coeffPointWordValue_cons_row (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (l : Fin Alphabet × Bool) (p : Word (Fin Alphabet)) :
    coeffPointWordValue T w A hd (l :: p) true =
      coeffPointWordValue T w A hd p true * coeffPointFactorValue T w A (letIdx l) hd true := by
  change (((l :: p).reverse).map (fun l => coeffPointFactorValue T w A (letIdx l) hd true)).prod =
    (p.reverse.map (fun l => coeffPointFactorValue T w A (letIdx l) hd true)).prod *
      coeffPointFactorValue T w A (letIdx l) hd true
  rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]

/-- Every legal word evaluates to a path of the same length. -/
theorem coeffPointWordValue_path (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (hd : 0 < d) (reverse : Bool) (p : Word (Fin Alphabet)) (hp : coeffPathWordLegal h d p) :
    ∃ q : Path, q.joins.length + 1 = p.length ∧
      coeffPointWordValue T w A hd p reverse =
        affinePath (coeffPointPencil T w) A q.first q.joins q.last := by
  induction p with
  | nil => exact (coeffPathWordLegal_nil h d hp).elim
  | cons l p ih =>
    by_cases hEmpty : p = []
    · subst p
      have ht := (coeffPathWordLegal_append h d [] l).mp hp
      let a := coeffPointFactorA d (letIdx l) hd
      let b := coeffPointFactorB d (letIdx l) hd
      refine ⟨⟨a, [], b⟩, rfl, ?_⟩
      have hf := coeffPointFactorValue_terminal T w A (letIdx l) hd ht.1 ht.2.1 reverse
      cases reverse <;> simpa [coeffPointWordValue, affinePath, a, b] using hf
    · obtain ⟨hl, hp⟩ := (coeffPathWordLegal_cons h d p l hEmpty).mp hp
      obtain ⟨q, hLen, hVal⟩ := ih hp
      let f := coeffPointFactorCoefficient h d (letIdx l) hl
      let a := coeffPointFactorA d (letIdx l) hd
      let b := coeffPointFactorB d (letIdx l) hd
      cases reverse
      · refine ⟨⟨a, (f, b, q.first) :: q.joins, q.last⟩, ?_, ?_⟩
        · simpa only [List.length_cons] using congrArg (· + 1) hLen
        · rw [coeffPointWordValue_cons_column, hVal]
          exact congrArg (fun X => X * affinePath (coeffPointPencil T w) A q.first q.joins q.last)
            (coeffPointFactorValue_move T w A (letIdx l) hd hl false)
      · refine ⟨⟨q.first, q.joins ++ [(f, q.last, a)], b⟩, ?_, ?_⟩
        · simpa only [List.length_cons, List.length_append, List.length_singleton,
            List.length_nil] using
            congrArg (· + 1) hLen
        · rw [coeffPointWordValue_cons_row, hVal,
            coeffPointFactorValue_move T w A (letIdx l) hd hl true]
          change affinePath (coeffPointPencil T w) A q.first q.joins q.last *
              (coeffPointPencil T w f * copyBlock A a b) =
            affinePath (coeffPointPencil T w) A q.first (q.joins ++ [(f, q.last, a)]) b
          rw [affinePath_join, affinePath, Matrix.mul_assoc]

end Counting
