module

public import SchubertCounting.Paper.CountingCoeffPathRowWriter
public import SchubertCounting.Paper.CountingCoeffPathBorderSlots

/-!
# The original output as the left path endpoint

The left endpoint starts with the original output row in its first output slot.
The other rows are zero, and the state matrix and input map are identities.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {g h s : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))

/-- The constant system realizing the first padded output row. -/
def coeffPathRowStartLin (g : ℕ) : LinSystem (F.K z) (Fin g) (Fin s) (Fin s) (Fin s) where
  Q₀ := 1
  Qℓ := fun _ => 0
  B := 1
  C := Matrix.of fun i j => if i.val = 0 then S.C 0 j else 0

private theorem coeffPathOriginalOutput (j : Fin s) :
    sysReadS F z (sysCode F z S) s 1 1 0 s j = F.enc z (S.C 0 j) := by
  have hj : j.val < s + 1 := j.isLt.trans_le (Nat.le_succ _)
  rw [sysReadS_code S (by omega) (Nat.lt_succ_self _) hj]
  exact congrArg (F.enc z) (coeffBordAt_output S 0 0 j)

private theorem coeffPathRowEndEnt_eq {l i j : ℕ}
    (hi : i < s + s) (hj : j < s + s) :
    coeffPathRowEndEntS F z (sysCode F z S) s l i j =
      F.enc z (bordAt F z (coeffPathRowStartLin S g) l i j) := by
  unfold coeffPathRowEndEntS
  by_cases hi' : i < s <;> by_cases hj' : j < s
  · rw [coeffBordAt_state _ l ⟨i, hi'⟩ ⟨j, hj'⟩, coeffStateSlot]
    simp only [hi', ite_true, Nat.not_le_of_lt hj', false_and, ite_false, coeffPathRowStartLin,
      Matrix.one_apply, Fin.ext_iff, Matrix.zero_apply, F.one_eq, F.zero_eq]
    split_ifs <;> rfl
  · let I : Fin s := ⟨i, hi'⟩
    let J : Fin s := ⟨j - s, by omega⟩
    have he : s + J.val = j := by dsimp [J]; omega
    have hge : s ≤ j := by omega
    have hne : i ≠ j := by omega
    rw [← he, coeffBordAt_input _ l I J, he]
    simp only [hi', hne, hge, true_and, ite_true, ite_false, coeffPathRowStartLin, Matrix.one_apply,
      Fin.ext_iff, F.one_eq, F.negC_enc, F.zero_eq]
    dsimp only [I, J]
    split_ifs <;> simp_all
  · let I : Fin s := ⟨i - s, by omega⟩
    let J : Fin s := ⟨j, hj'⟩
    have he : s + I.val = i := by dsimp [I]; omega
    rw [← he, coeffBordAt_output _ l I J, he, coeffPathOriginalOutput S J]
    have h0 : i - s = 0 ↔ i = s := by omega
    simp only [hi', hj', ite_false, coeffPathRowStartLin, Matrix.of_apply, F.zero_eq]
    dsimp only [I, J]
    simp only [h0, and_true]
    split_ifs <;> simp_all
  · let I : Fin s := ⟨i - s, by omega⟩
    let J : Fin s := ⟨j - s, by omega⟩
    have he₁ : s + I.val = i := by dsimp [I]; omega
    have he₂ : s + J.val = j := by dsimp [J]; omega
    rw [← he₁, ← he₂, coeffBordAt_corner, he₁, he₂]
    simp [hi', hj', F.zero_eq]

/-- The original output row evaluated over the first group. -/
noncomputable def coeffPointOutputVec (w : Fin g → ℤ) :
    Fin s → SeriesField (F.K z) (Fin g) w :=
  fun i => algebraMap (F.K z) _ (S.C 0 i)

end Counting
