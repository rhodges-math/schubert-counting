module

public import SchubertCounting.Paper.CountingDetOrder
public import SchubertCounting.Paper.CountingRankDigitBorder

/-! # Determinant order from an inverse entry

The complementary scalar Schur entry has inverse equal to the bottom-right entry
of the full inverse. The two unitriangular factors have order zero.
-/

@[expose] public section

namespace Counting

open CostChange Matrix SkewFields

variable {D n : Type*} [DivisionRing D] [Fintype n] [DecidableEq n]

/-- The order of a full square is the order of its full minor minus the inverse-entry order. -/
theorem detOrder_schur_entry {M Mi : Matrix n n (Laur D)} {d : ℤ}
    (hM : IsOrdDet M d) (hMi₁ : M * Mi = 1) (hMi₂ : Mi * M = 1)
    (B : Matrix n (Fin 1) (Laur D)) (C : Matrix (Fin 1) n (Laur D))
    (A : Matrix (Fin 1) (Fin 1) (Laur D)) (I : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) (Laur D))
    (hI : fromBlocks M B C A * I = 1) :
    I (.inr 0) (.inr 0) ≠ 0 ∧
      detOrder (fromBlocks M B C A) = ((d - ordZ (I (.inr 0) (.inr 0)) : ℤ) : WithTop ℤ) := by
  let G := fromBlocks M B C A
  let S := (A - C * Mi * B) 0 0
  let L : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) (Laur D) :=
    fromBlocks 1 0 (C * Mi) (1 : Matrix (Fin 1) (Fin 1) (Laur D))
  let R : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) (Laur D) :=
    fromBlocks 1 (Mi * B) 0 (1 : Matrix (Fin 1) (Fin 1) (Laur D))
  let L' : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) (Laur D) :=
    fromBlocks 1 0 (-(C * Mi)) (1 : Matrix (Fin 1) (Fin 1) (Laur D))
  let R' : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) (Laur D) :=
    fromBlocks 1 (-(Mi * B)) 0 (1 : Matrix (Fin 1) (Fin 1) (Laur D))
  let J := fromBlocks M 0 0 (scalarMat S)
  have hS : scalarMat S = A - C * Mi * B := by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    rfl
  have hFactor : G = L * J * R := by
    change fromBlocks M B C A = fromBlocks 1 0 (C * Mi) 1 *
      fromBlocks M 0 0 (scalarMat S) * fromBlocks 1 (Mi * B) 0 1
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, hS]
    rw [Matrix.mul_assoc C Mi M, hMi₂, Matrix.mul_one, ← Matrix.mul_assoc M Mi B,
      hMi₁, Matrix.one_mul]
    congr 1
    simp [Matrix.mul_assoc]
  have hLL : L' * L = 1 := by simp [L', L, fromBlocks_multiply]
  have hLL' : L * L' = 1 := by simp [L', L, fromBlocks_multiply]
  have hRR : R * R' = 1 := by simp [R', R, fromBlocks_multiply]
  have hElim : L' * G * R' = J := calc
    L' * G * R' = (L' * L) * J * (R * R') := by rw [hFactor]; simp only [Matrix.mul_assoc]
    _ = J := by rw [hLL, hRR, Matrix.one_mul, Matrix.mul_one]
  have hIG : I * G = 1 := mul_eq_one_comm_of_divisionRing hI
  have hG : IsUnit G := (isUnit_iff_mulVec_eq_zero G).mpr fun x hx => by
    have h := congrArg (fun v => I *ᵥ v) hx
    simpa only [Matrix.mulVec_mulVec, hIG, Matrix.one_mulVec, Matrix.mulVec_zero] using h
  have hJ : IsUnit J := hElim ▸
    (((isOrdDet_lower (-(C * Mi))).isUnit).mul hG).mul (isOrdDet_upper (-(Mi * B))).isUnit
  have hS0 : S ≠ 0 := fun h => by
    let v : n ⊕ Fin 1 → Laur D := Sum.elim (fun _ => 0) (fun _ => 1)
    have hz : J *ᵥ v = 0 := by
      funext i
      cases i <;> simp [J, v, scalarMat, h, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    exact one_ne_zero (congrFun ((isUnit_iff_mulVec_eq_zero J).mp hJ v hz) (.inr 0))
  let J' := fromBlocks Mi 0 0 (scalarMat S⁻¹)
  let W := R' * J' * L'
  have hScalarInv : scalarMat S * scalarMat S⁻¹ = 1 := by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [scalarMat, Matrix.mul_apply, mul_inv_cancel₀ hS0]
  have hJJ' : J * J' = 1 := by
    simp [J, J', fromBlocks_multiply, hMi₁, hScalarInv]
  have hGW : G * W = 1 := calc
    G * W = L * (J * (R * R') * J') * L' := by rw [hFactor]; simp only [W, Matrix.mul_assoc]
    _ = 1 := by rw [hRR, Matrix.mul_one, hJJ', Matrix.mul_one, hLL']
  have hIW : I = W := calc
    I = I * 1 := (Matrix.mul_one _).symm
    _ = (I * G) * W := by rw [Matrix.mul_assoc, hGW]
    _ = W := by rw [hIG, Matrix.one_mul]
  have hEntry : I (.inr 0) (.inr 0) = S⁻¹ := by
    rw [hIW]
    simp [W, R', J', L', fromBlocks_multiply, scalarMat]
  have hOrdInv : ordZ (S⁻¹) = -ordZ S := by
    have h := (ordZ_mul hS0 (inv_ne_zero hS0)).1
    have hOne : ordZ (1 : Laur D) = 0 := by
      rw [← map_one (MNSeries.C : D →+* Laur D)]
      exact ordZ_eq (fun j hj => by rw [coeffL_C, ite_eq_right (by omega)])
        (by rw [coeffL_C, ite_eq_left rfl]; exact one_ne_zero)
    rw [mul_inv_cancel₀ hS0, hOne] at h
    omega
  have hOrd := ((isOrdDet_lower (C * Mi)).mul
    (CostChange.IsOrdDet.fromBlocks_diag hM (isOrdDet_scalarMat hS0))).mul
    (isOrdDet_upper (Mi * B))
  rw [zero_add, add_zero, ← hFactor] at hOrd
  change I (.inr 0) (.inr 0) ≠ 0 ∧ detOrder G = _
  rw [hEntry, hOrdInv]
  refine ⟨inv_ne_zero hS0, ?_⟩
  rw [detOrder_eq_finite hOrd, sub_neg_eq_add]

end Counting
