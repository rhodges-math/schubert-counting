module

public import SchubertCounting.Paper.CountingSpanValue
public import SchubertCounting.Paper.CountingValuedChartPath

/-! # Removing the final row of a Monge insertion product

Multiplication on the right by the lower bidiagonal inverse of the final insertion clears the
last row. On the leading square, each nonzero correction has larger value than the entry it
changes, so all lower triangular values are retained.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- The coefficient of the elementary shear at a column of the last insertion. -/
def lastRowRatio (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin n) : K :=
  (L (Fin.last n) j.succ)⁻¹ * L (Fin.last n) j.castSucc

/-- The lower bidiagonal factor which removes the last insertion. -/
def lastInsertionInv (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  1 - ∑ j : Fin n, single j.succ j.castSucc (lastRowRatio L j)

/-- The matrix obtained by removing the last insertion. -/
def stripLastInsertion (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K := L * lastInsertionInv L

/-- The correction to each column other than the last uses its right neighbor. -/
theorem stripLastInsertion_apply (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) (j : Fin n) :
    stripLastInsertion L i j.castSucc =
      L i j.castSucc - L i j.succ * lastRowRatio L j := by
  rw [stripLastInsertion, lastInsertionInv, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum,
    Matrix.sub_apply, Matrix.sum_apply, Finset.sum_eq_single j]
  · rw [mul_single_apply_same]
  · intro k _ hk
    exact mul_single_apply_of_ne (hbj := fun h => hk (Fin.castSucc_injective _ h.symm)) ..
  · simp

/-- Removing the last insertion leaves the last column intact. -/
theorem stripLastInsertion_last (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    stripLastInsertion L i (Fin.last n) = L i (Fin.last n) := by
  rw [stripLastInsertion, lastInsertionInv, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum,
    Matrix.sub_apply, Matrix.sum_apply]
  have hzero : ∑ j : Fin n, (L * single j.succ j.castSucc (lastRowRatio L j)) i (Fin.last n) =
      0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact mul_single_apply_of_ne (hbj := (Fin.castSucc_lt_last j).ne') ..
  rw [hzero, sub_zero]

/-- The inverse of the last insertion clears each off-diagonal entry of the last row. -/
theorem stripLastInsertion_bottom (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin n)
    (h : L (Fin.last n) j.succ ≠ 0) :
    stripLastInsertion L (Fin.last n) j.castSucc = 0 := by
  rw [stripLastInsertion_apply, lastRowRatio, ← mul_assoc, mul_inv_cancel₀ h, one_mul, sub_self]

/-- The last insertion coefficient has the value of a successive row difference. -/
theorem val0_lastRowRatio (ν : AddValuation K (WithTop Γ))
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {j : Fin n} (h₁ : L (Fin.last n) j.castSucc ≠ 0)
    (h₂ : L (Fin.last n) j.succ ≠ 0) :
    val0 ν (lastRowRatio L j) = val0 ν (L (Fin.last n) j.castSucc) -
      val0 ν (L (Fin.last n) j.succ) := by
  rw [lastRowRatio, val0_mul ν (inv_ne_zero h₂) h₁, val0_inv ν h₂]
  abel

/-- Removing the last insertion preserves every value on the leading lower triangle. -/
theorem stripLastInsertion_value (ν : AddValuation K (WithTop Γ))
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hL : IsLowerUni L)
    (hnz : ∀ r c, c ≤ r → L r c ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos (n + 1) => val0 ν (L e.row e.col)))
    {i j : Fin n} (hji : j ≤ i) :
    stripLastInsertion L i.castSucc j.castSucc ≠ 0 ∧
      val0 ν (stripLastInsertion L i.castSucc j.castSucc) = val0 ν (L i.castSucc j.castSucc) := by
  rw [stripLastInsertion_apply]
  have hjj : j.castSucc < j.succ := by simp [Fin.lt_def]
  rcases lt_or_eq_of_le hji with h | rfl
  · have hli : j.succ ≤ i.castSucc := by
      exact Nat.succ_le_of_lt h
    have hik : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
    have hjk := (Fin.castSucc_lt_last j).le
    have hlk := hli.trans hik.le
    have hq : lastRowRatio L j ≠ 0 := mul_ne_zero (inv_ne_zero (hnz _ _ hlk)) (hnz _ _ hjk)
    apply val0_sub_of_lt ν (hnz _ _ (hjj.le.trans hli)) (mul_ne_zero (hnz _ _ hli) hq)
    rw [val0_mul ν (hnz _ _ hli) hq, val0_lastRowRatio ν (hnz _ _ hjk) (hnz _ _ hlk)]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      hM.lt_correction hjj hli hik
  · simp [hL.1 _ _ hjj, hL.2]

/-- The leading square after removing the last insertion is lower unitriangular. -/
theorem stripLastInsertion_isLowerUni
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hL : IsLowerUni L) :
    IsLowerUni ((stripLastInsertion L).submatrix Fin.castSucc Fin.castSucc) := by
  refine ⟨fun r c hrc => ?_, fun i => ?_⟩
  · have h₁ : r.castSucc < c.castSucc := hrc
    have h₂ : c.castSucc < c.succ := by simp [Fin.lt_def]
    simp [submatrix_apply, stripLastInsertion_apply, hL.1 _ _ h₁, hL.1 _ _ (h₁.trans h₂)]
  · have hi : i.castSucc < i.succ := by simp [Fin.lt_def]
    simp [submatrix_apply, stripLastInsertion_apply, hL.1 _ _ hi, hL.2]

end Counting
