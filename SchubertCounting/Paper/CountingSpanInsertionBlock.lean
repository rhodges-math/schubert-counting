module

public import SchubertCounting.Paper.CountingSpanInsert
public import SchubertCounting.Paper.CountingValuedChartRoot

/-! # The full descending insertion block and its bidiagonal inverse -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- The full product of decreasing lower simple-root factors up to a specified row. -/
def fullInsertionBlock (q : Fin n → K) :
    (k : ℕ) → k ≤ n → (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ
  | 0, _ => 1
  | k + 1, hk =>
    simpleLowerUnit (n := n + 1) ⟨k, hk⟩ (q ⟨k, hk⟩) *
      fullInsertionBlock q k (Nat.le_of_succ_le hk)

/-- An elementary subdiagonal entry for the given insertion. -/
def insertionEntry (q : Fin n → K) (j : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  single j.succ j.castSucc (q j)

/-- The inverse of a full descending insertion has only the negative subdiagonal parameters. -/
theorem fullInsertionBlock_inv (q : Fin n → K) (k : ℕ) (hk : k ≤ n) :
    (fullInsertionBlock q k hk).inv =
      1 - ∑ j : Fin k, insertionEntry q (Fin.castLE hk j) := by
  induction k with
  | zero => simp [fullInsertionBlock]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    let B := fullInsertionBlock q k (Nat.le_of_succ_le hk)
    let S := ∑ i : Fin k, insertionEntry q (Fin.castLE (Nat.le_of_succ_le hk) i)
    have hB : (B⁻¹).val = 1 - S := ih _
    have hs : ∑ i : Fin (k + 1), insertionEntry q (Fin.castLE hk i) =
        S + insertionEntry q j := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hz : S * insertionEntry q j = 0 := by
      dsimp only [S]
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      change single (Fin.castLE (Nat.le_of_succ_le hk) i).succ
          (Fin.castLE (Nat.le_of_succ_le hk) i).castSucc (q (Fin.castLE (Nat.le_of_succ_le hk) i)) *
        single j.succ j.castSucc (q j) = 0
      apply single_mul_single_of_ne
      intro he
      have hev := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_castLE, j] at hev
      exact (Nat.not_lt_of_ge (by omega)) i.isLt
    change ((simpleLowerUnit (n := n + 1) j (q j) * B)⁻¹).val = _
    rw [_root_.mul_inv_rev, Units.val_mul, hB, hs]
    change (1 - S) * (1 + single j.succ j.castSucc (-q j)) =
      1 - (S + insertionEntry q j)
    rw [← Matrix.single_neg, ← sub_eq_add_neg]
    change (1 - S) * (1 - insertionEntry q j) = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hz, sub_zero]
    abel

/-- Removing and restoring a full insertion recovers the original matrix. -/
theorem stripLastInsertion_restore (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    stripLastInsertion L * (fullInsertionBlock (lastRowRatio L) n le_rfl).val = L := by
  let B := fullInsertionBlock (lastRowRatio L) n le_rfl
  have he : B.inv = lastInsertionInv L := by
    rw [fullInsertionBlock_inv]
    rfl
  rw [stripLastInsertion, ← he, Matrix.mul_assoc, B.inv_val, Matrix.mul_one]

end Counting
