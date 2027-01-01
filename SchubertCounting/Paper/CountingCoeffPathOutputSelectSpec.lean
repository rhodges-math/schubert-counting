module

public import SchubertCounting.Paper.CountingCoeffPathOutputSelect
public import SchubertCounting.Paper.CountingCoeffPathOutputSubmatrix
public import SchubertCounting.Paper.CountingCoeffPathBorderSlots

/-!
# Semantics of the consecutive path endpoint selection

Only the constant input and output borders change. The state inverse of the
original path product is also the inverse for its selected output.
-/

@[expose] public section

namespace Counting

open FPLinearAlgebra SkewFP LeadingCode

variable {F : FieldCode} {z : List Bool} {g m n r c : ℕ}
  (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))

/-- An offset index in a rectangular output block. -/
def coeffPathOutputIndex {r n : ℕ} (start : ℕ) (hs : start + r ≤ n) (i : Fin r) :
    Fin n :=
  ⟨start + i.val, (Nat.add_lt_add_left i.isLt start).trans_le hs⟩

/-- The consecutive path endpoint selector writes exactly the indicated output submatrix. -/
theorem coeffPathOutputSelectS_eq (rowStart colStart : ℕ)
    (hr : rowStart + r ≤ n) (hc : colStart + c ≤ n) :
    coeffPathOutputSelectS F z (sysCode F z S) g m n r c rowStart colStart =
      sysCode F z (coeffOutputSubmatrixSys S (coeffPathOutputIndex rowStart hr)
        (coeffPathOutputIndex colStart hc)) := by
  let R := coeffPathOutputIndex rowStart hr
  let C := coeffPathOutputIndex colStart hc
  let read l i j := sysReadS F z (sysCode F z S) m n n l
    (if i < m then i else i + rowStart) (if j < m then j else j + colStart)
  let P := (m + r) * (m + c)
  change (List.range ((2 * g + 1) * P)).flatMap (fun i =>
      read (i / P) (i % P / (m + c)) (i % P % (m + c))) =
    sysCode F z (coeffOutputSubmatrixSys S R C)
  refine coeffEncodeBorders (coeffOutputSubmatrixSys S R C) read ?_
  intro l hl i hi j hj
  dsimp only [read]
  by_cases hi' : i < m <;> by_cases hj' : j < m
  · rw [ite_eq_left hi', ite_eq_left hj', coeffRead_state S hl ⟨i, hi'⟩ ⟨j, hj'⟩,
      coeffBordAt_state _ l ⟨i, hi'⟩ ⟨j, hj'⟩]
    rfl
  · let J : Fin c := ⟨j - m, by omega⟩
    have h₁ : m + J.val = j := by dsimp [J]; omega
    have h₂ : m + (C J).val = j + colStart := by dsimp [C, coeffPathOutputIndex, J]; omega
    rw [ite_eq_left hi', ite_eq_right hj', ← h₂,
      sysReadS_code S hl (hi'.trans_le (Nat.le_add_right _ _)) (Nat.add_lt_add_left (C J).isLt m),
      coeffBordAt_input S l ⟨i, hi'⟩ (C J), ← h₁, coeffBordAt_input _ l ⟨i, hi'⟩ J]
    rfl
  · let I : Fin r := ⟨i - m, by omega⟩
    have h₁ : m + I.val = i := by dsimp [I]; omega
    have h₂ : m + (R I).val = i + rowStart := by dsimp [R, coeffPathOutputIndex, I]; omega
    rw [ite_eq_right hi', ite_eq_left hj', ← h₂,
      sysReadS_code S hl (Nat.add_lt_add_left (R I).isLt m) (hj'.trans_le (Nat.le_add_right _ _)),
      coeffBordAt_output S l (R I) ⟨j, hj'⟩, ← h₁, coeffBordAt_output _ l I ⟨j, hj'⟩]
    rfl
  · let I : Fin r := ⟨i - m, by omega⟩
    let J : Fin c := ⟨j - m, by omega⟩
    have h₁ : m + I.val = i := by dsimp [I]; omega
    have h₂ : m + (R I).val = i + rowStart := by dsimp [R, coeffPathOutputIndex, I]; omega
    have h₃ : m + J.val = j := by dsimp [J]; omega
    have h₄ : m + (C J).val = j + colStart := by dsimp [C, coeffPathOutputIndex, J]; omega
    rw [ite_eq_right hi', ite_eq_right hj', ← h₂, ← h₄,
      sysReadS_code S hl (Nat.add_lt_add_left (R I).isLt m) (Nat.add_lt_add_left (C J).isLt m),
      coeffBordAt_corner S l (R I) (C J), ← h₁, ← h₃, coeffBordAt_corner _ l I J]

end Counting
