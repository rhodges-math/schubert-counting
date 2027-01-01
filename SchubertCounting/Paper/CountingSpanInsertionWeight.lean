module

public import SchubertCounting.Paper.CountingLabelPositions
public import SchubertCounting.Paper.CountingSpanDimension
public import Mathlib.Tactic.Abel

/-! # The basis of target values used by the full insertion product -/

@[expose] public section

namespace Counting

open Submodule

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The insertion value at a diagonal position is the original diagonal value. At a strict lower
position it is the successive column difference after diagonal normalization. -/
def rowInsertionWeight (ω : LowerPos n → V) (e : LowerPos n) : V :=
  if h : e.col < e.row then
    let j : Fin n := ⟨e.col.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) e.row.isLt⟩
    ω e - ω (LowerPos.mk e.row j (Nat.succ_le_of_lt h)) -
      ω (LowerPos.mk e.col e.col le_rfl) + ω (LowerPos.mk j j le_rfl)
  else ω e

omit [Module ℚ V] in
/-- The diagonal coordinates are included unchanged. -/
theorem rowInsertionWeight_diag (ω : LowerPos n → V) (j : Fin n) :
    rowInsertionWeight ω (LowerPos.mk j j le_rfl) = ω (LowerPos.mk j j le_rfl) := by
  simp [rowInsertionWeight]

/-- Telescoping the successive differences recovers every original target value. -/
theorem mem_span_rowInsertionWeight (ω : LowerPos n → V) (e : LowerPos n) :
    ω e ∈ span ℚ (Set.range (rowInsertionWeight ω)) := by
  classical
  let W := span ℚ (Set.range (rowInsertionWeight ω))
  have hD (i : Fin n) : ω (LowerPos.mk i i le_rfl) ∈ W := by
    rw [← rowInsertionWeight_diag ω i]
    exact subset_span (Set.mem_range_self _)
  have hNew (f : LowerPos n) : rowInsertionWeight ω f ∈ W :=
    subset_span (Set.mem_range_self f)
  let μ (f : LowerPos n) := f.row.val - f.col.val
  induction e using (InvImage.wf μ (wellFounded_lt (α := ℕ))).induction with
  | h e ih =>
    by_cases he : e.col < e.row
    · let j : Fin n := ⟨e.col.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt he) e.row.isLt⟩
      let k := LowerPos.mk e.row j (Nat.succ_le_of_lt he)
      have hk : k.row.val - k.col.val < e.row.val - e.col.val := by
        change e.row.val - (e.col.val + 1) < e.row.val - e.col.val
        omega
      have hdiff : rowInsertionWeight ω e + ω k +
          ω (LowerPos.mk e.col e.col le_rfl) - ω (LowerPos.mk j j le_rfl) = ω e := by
        rw [rowInsertionWeight, dite_eq_left he]
        change ω e - ω k - ω (LowerPos.mk e.col e.col le_rfl) + ω (LowerPos.mk j j le_rfl) +
          ω k + ω (LowerPos.mk e.col e.col le_rfl) - ω (LowerPos.mk j j le_rfl) = ω e
        abel
      rw [← hdiff]
      exact W.sub_mem (W.add_mem (W.add_mem (hNew e) (ih k hk)) (hD e.col)) (hD j)
    · simpa only [rowInsertionWeight, dite_eq_right he] using hNew e

/-- The insertion values are independent and span the target values. -/
theorem rowInsertionWeight_basis {ω : LowerPos n → V} (hω : LinearIndependent ℚ ω) :
    LinearIndependent ℚ (rowInsertionWeight ω) ∧
      span ℚ (Set.range ω) = span ℚ (Set.range (rowInsertionWeight ω)) := by
  exact (span_eq_of_containing_independent hω le_rfl (mem_span_rowInsertionWeight ω)).2

end Counting
