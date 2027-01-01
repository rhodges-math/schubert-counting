module

public import SchubertCounting.Paper.CountingFPOptColumnSys

/-!
# Correctness of the selected-input system code

Masking an input column is implemented by a zero block, while selecting a column
copies only its coefficients. This realizes both the prefix tests and the eventual
basis selection.
-/

@[expose] public section

namespace Counting.OptFP

open FPLinearAlgebra Matrix SkewFields SkewFP FPNormRank

variable {K : Type*} [Field K] {g m p q u : ℕ}

/-- Read a natural index as a chosen column, with out-of-range values marking zero. -/
def pickFinColumn (idx : ℕ → ℕ) (j : Fin u) : Option (Fin q) :=
  if h : idx j < q then some ⟨idx j, h⟩ else none

private theorem bordL_pickInput_inl
    (S : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p)) (idx : Fin u → Option (Fin q))
    (l : ℕ) (i : Fin m ⊕ Fin p) (j : Fin m) :
    bordL (pickInputSys S idx) l i (.inl j) = bordL S l i (.inl j) := by
  cases i <;> unfold bordL <;> split_ifs <;> rfl

private theorem bordL_pickInput_inr
    (S : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p)) (idx : Fin u → Option (Fin q))
    (l : ℕ) (i : Fin m ⊕ Fin p) (j : Fin u) :
    bordL (pickInputSys S idx) l i (.inr j) =
      (idx j).elim 0 (fun c => bordL S l i (.inr c)) := by
  cases i <;> cases h : idx j <;> unfold bordL <;> split_ifs <;>
    simp [pickInputSys, LinSystem.bord₀, LinSystem.bordℓ, Matrix.neg_apply, h]

variable {F : FieldCode} {z : List Bool}
  (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p)) (idx : ℕ → ℕ)

private theorem pickInputBorderS_eq {l i j : ℕ}
    (hl : l < 2 * g + 1) (hi : i < m + p) (hj : j < m + u) :
    pickInputBorderS F z (sysCode F z S) idx m p q l i j =
      F.enc z (bordAt F z (pickInputSys S (pickFinColumn idx : Fin u → _)) l i j) := by
  rw [bordAt_eq_bordL, dite_eq_left ⟨hi, hj⟩]
  unfold pickInputBorderS
  by_cases h : j < m
  · rw [ite_eq_left h, fsum_lt h, bordL_pickInput_inl,
      rectBorderRead_eq S hl hi (h.trans_le (Nat.le_add_right m q)), fsum_lt h]
  · rw [ite_eq_right h, fsum_ge (not_lt.mp h), bordL_pickInput_inr]
    by_cases hj' : idx (j - m) < q
    · rw [ite_eq_left hj', pickFinColumn, dite_eq_left hj', Option.elim_some,
        rectBorderRead_eq S hl hi (Nat.add_lt_add_left hj' m), finSumFinEquiv_symm_natAdd' hj']
    · rw [ite_eq_right hj', pickFinColumn, dite_eq_right hj', Option.elim_none, F.zero_eq]

/-- The code with selected inputs equals the serialization of the selected system. -/
theorem pickInputSysCode_eq :
    pickInputSysCode F z (sysCode F z S) idx g m p q u =
      sysCode F z (pickInputSys S (pickFinColumn idx : Fin u → _)) := by
  unfold pickInputSysCode sysCode
  refine flatMap_range_congr fun v hv => ?_
  have hr : v % ((m + p) * (m + u)) < (m + p) * (m + u) := mod_lt_of_lt_mul' hv
  exact pickInputBorderS_eq S idx (div_lt_of_lt_mul' hv) (div_lt_of_lt_mul' hr)
    (mod_lt_of_lt_mul' hr)

end Counting.OptFP

