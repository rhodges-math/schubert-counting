module

public import SchubertCounting.Paper.CountingSpanInsert

/-! # Diagonal normalization of a lower triangular Monge target -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- Divide each column by its diagonal element on the right. -/
def normalizeMongeTarget (g : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  g * diagonal fun i => (g i i)⁻¹

/-- The normalized entry uses the diagonal element of its column. -/
theorem normalizeMongeTarget_apply (g : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    normalizeMongeTarget g i j = g i j * (g j j)⁻¹ := by
  rw [normalizeMongeTarget, Matrix.mul_diagonal]

/-- A lower triangular target with nonzero diagonal normalizes to a lower unitriangular one. -/
theorem normalizeMongeTarget_unitri {g : Matrix (Fin n) (Fin n) K}
    (hl : ∀ i j, i < j → g i j = 0) (hd : ∀ i, g i i ≠ 0) :
    IsLowerUni (normalizeMongeTarget g) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [normalizeMongeTarget_apply, hl i j h, zero_mul]
  · rw [normalizeMongeTarget_apply, mul_inv_cancel₀ (hd i)]

/-- Reattaching the original diagonal inverts normalization. -/
theorem normalizeMongeTarget_mul_diag {g : Matrix (Fin n) (Fin n) K} (hd : ∀ i, g i i ≠ 0) :
    normalizeMongeTarget g * diagonal (fun i => g i i) = g := by
  ext i j
  rw [Matrix.mul_diagonal, normalizeMongeTarget_apply, mul_assoc, inv_mul_cancel₀ (hd j), mul_one]

/-- Normalization preserves nonzero lower triangular entries. -/
theorem normalizeMongeTarget_ne_zero {g : Matrix (Fin n) (Fin n) K}
    (hnz : ∀ i j, j ≤ i → g i j ≠ 0) (i j : Fin n) (hij : j ≤ i) :
    normalizeMongeTarget g i j ≠ 0 := by
  rw [normalizeMongeTarget_apply]
  exact mul_ne_zero (hnz i j hij) (inv_ne_zero (hnz j j le_rfl))

/-- Normalization subtracts the diagonal value of the column. -/
theorem val0_normalizeMongeTarget (ν : AddValuation K (WithTop Γ))
    {g : Matrix (Fin n) (Fin n) K} (hnz : ∀ i j, j ≤ i → g i j ≠ 0) (i j : Fin n)
    (hij : j ≤ i) :
    val0 ν (normalizeMongeTarget g i j) = val0 ν (g i j) - val0 ν (g j j) := by
  rw [normalizeMongeTarget_apply, val0_mul ν (hnz i j hij) (inv_ne_zero (hnz j j le_rfl)),
    val0_inv ν (hnz j j le_rfl), sub_eq_add_neg]

/-- The Monge inequalities survive normalization because both sides use the same columns. -/
theorem normalizeMongeTarget_monge (ν : AddValuation K (WithTop Γ))
    {g : Matrix (Fin n) (Fin n) K} (hnz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos n => val0 ν (g e.row e.col))) :
    IsStrictMongeValue (fun e : LowerPos n => val0 ν (normalizeMongeTarget g e.row e.col)) := by
  intro i k j l hjl hli hik
  simp only [LowerPos.row_mk, LowerPos.col_mk]
  rw [val0_normalizeMongeTarget ν hnz i j (hjl.le.trans hli),
    val0_normalizeMongeTarget ν hnz k l (hli.trans hik.le), val0_normalizeMongeTarget ν hnz i l hli,
    val0_normalizeMongeTarget ν hnz k j (hjl.le.trans (hli.trans hik.le))]
  calc
    _ = (val0 ν (g i j) + val0 ν (g k l)) - (val0 ν (g j j) + val0 ν (g l l)) := by abel
    _ < (val0 ν (g i l) + val0 ν (g k j)) - (val0 ν (g j j) + val0 ν (g l l)) :=
      sub_lt_sub_right (hM i k j l hjl hli hik) _
    _ = _ := by abel

end Counting
