module

public import SchubertCounting.Paper.CountingCoeffPathPointCode

/-!
# Numeric affine slots and borders

Path factor writers use numeric letter slots and flattened state indices. These
formulas identify each constant or signed slot and the two ends of a system.
-/

@[expose] public section

namespace Counting

open FPLinearAlgebra SkewFP LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {g m p q : ℕ}
  (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))

/-- One numeric state coefficient, using the constant slot followed by the signed letters. -/
def coeffStateSlot (l : ℕ) (i j : Fin m) : F.K z :=
  if l = 0 then S.Q₀ i j else if h : l - 1 < 2 * g then S.Qℓ (letOf (l - 1) h) i j else 0

/-- Slot `0` is the constant state coefficient. -/
@[simp] theorem coeffStateSlot_zero (i j : Fin m) : coeffStateSlot S 0 i j = S.Q₀ i j := rfl

/-- The slot after a signed letter is its state coefficient. -/
@[simp] theorem coeffStateSlot_letter (l : Fin g × Bool) (i j : Fin m) :
    coeffStateSlot S (letIdx l + 1) i j = S.Qℓ l i j := by
  simp [coeffStateSlot, letIdx_lt, letOf_letIdx]

/-- A state entry of the bordered matrix of a system is precisely its state coefficient. -/
theorem coeffBordAt_state (l : ℕ) (i j : Fin m) :
    bordAt F z S l i j = coeffStateSlot S l i j := by
  have hi : i.val < m + p := i.isLt.trans_le (Nat.le_add_right _ _)
  have hj : j.val < m + q := j.isLt.trans_le (Nat.le_add_right _ _)
  rw [bordAt, dite_eq_left ⟨hi, hj⟩]
  have he₁ : (⟨i.val, hi⟩ : Fin (m + p)) = finSumFinEquiv (Sum.inl i) := rfl
  have he₂ : (⟨j.val, hj⟩ : Fin (m + q)) = finSumFinEquiv (Sum.inl j) := rfl
  rw [he₁, he₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [coeffStateSlot, LinSystem.bord₀, LinSystem.bordℓ, fromBlocks_apply₁₁]

/-- The input block occupies the final bordered columns. -/
theorem coeffBordAt_input (l : ℕ) (i : Fin m) (j : Fin q) :
    bordAt F z S l i (m + j.val) = if l = 0 then -S.B i j else 0 := by
  have hi : i.val < m + p := i.isLt.trans_le (Nat.le_add_right _ _)
  have hj : m + j.val < m + q := Nat.add_lt_add_left j.isLt m
  rw [bordAt, dite_eq_left ⟨hi, hj⟩]
  have he₁ : (⟨i.val, hi⟩ : Fin (m + p)) = finSumFinEquiv (Sum.inl i) := rfl
  have he₂ : (⟨m + j.val, hj⟩ : Fin (m + q)) = finSumFinEquiv (Sum.inr j) := rfl
  rw [he₁, he₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [LinSystem.bord₀, LinSystem.bordℓ]

/-- The output block occupies the final bordered rows. -/
theorem coeffBordAt_output (l : ℕ) (i : Fin p) (j : Fin m) :
    bordAt F z S l (m + i.val) j = if l = 0 then S.C i j else 0 := by
  have hi : m + i.val < m + p := Nat.add_lt_add_left i.isLt m
  have hj : j.val < m + q := j.isLt.trans_le (Nat.le_add_right _ _)
  rw [bordAt, dite_eq_left ⟨hi, hj⟩]
  have he₁ : (⟨m + i.val, hi⟩ : Fin (m + p)) = finSumFinEquiv (Sum.inr i) := rfl
  have he₂ : (⟨j.val, hj⟩ : Fin (m + q)) = finSumFinEquiv (Sum.inl j) := rfl
  rw [he₁, he₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [LinSystem.bord₀, LinSystem.bordℓ]

/-- The bottom-right corner of every bordered coefficient is zero. -/
theorem coeffBordAt_corner (l : ℕ) (i : Fin p) (j : Fin q) :
    bordAt F z S l (m + i.val) (m + j.val) = 0 := by
  have hi : m + i.val < m + p := Nat.add_lt_add_left i.isLt m
  have hj : m + j.val < m + q := Nat.add_lt_add_left j.isLt m
  rw [bordAt, dite_eq_left ⟨hi, hj⟩]
  have he₁ : (⟨m + i.val, hi⟩ : Fin (m + p)) = finSumFinEquiv (Sum.inr i) := rfl
  have he₂ : (⟨m + j.val, hj⟩ : Fin (m + q)) = finSumFinEquiv (Sum.inr j) := rfl
  rw [he₁, he₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [LinSystem.bord₀, LinSystem.bordℓ]

/-- The encoded read of a state slot is the code of that state coefficient. -/
theorem coeffRead_state {l : ℕ} (hl : l < 2 * g + 1) (i j : Fin m) :
    sysReadS F z (sysCode F z S) m p q l i j = F.enc z (coeffStateSlot S l i j) := by
  rw [sysReadS_code S hl (i.isLt.trans_le (Nat.le_add_right _ _))
    (j.isLt.trans_le (Nat.le_add_right _ _)), coeffBordAt_state]

/-- Encoding the entries of a bordered system row by row returns its system code. -/
theorem coeffEncodeBorders (read : ℕ → ℕ → ℕ → List Bool)
    (h : ∀ l < 2 * g + 1, ∀ i < m + p, ∀ j < m + q, read l i j = F.enc z (bordAt F z S l i j)) :
    (List.range ((2 * g + 1) * ((m + p) * (m + q)))).flatMap
      (fun v => read (v / ((m + p) * (m + q))) (v % ((m + p) * (m + q)) / (m + q))
        (v % ((m + p) * (m + q)) % (m + q))) = sysCode F z S := by
  unfold sysCode
  refine List.flatMap_congr fun v hv => ?_
  have hl := List.mem_range.1 hv
  have hi := mod_lt_of_lt_mul' hl
  exact h _ (div_lt_of_lt_mul' hl) _ (div_lt_of_lt_mul' hi) _ (mod_lt_of_lt_mul' hi)

end Counting
