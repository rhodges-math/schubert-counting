module

public import SchubertCounting.Paper.CountingFormsTarget
public import SchubertCounting.Paper.CountingThirdFlag

/-!
# The diagonal factor in the proof of the differential identity `D R_g D* = 𝒦`

Write `g = U P_{w₀} τ V` as in (4.3). A block diagonal covector `b'` on `δτ τ⁻¹` pulls back to
`η = V⁻¹ τ⁻¹ b' P_{w₀} U⁻¹`. Then `P_L = g η = U (P_{w₀} b' P_{w₀}) U⁻¹` and
`P_R = η g = V⁻¹ (τ⁻¹ b' τ) V` are upper triangular, so `R_g η = g diag P_R`, a right diagonal
variation (`targetForm_diagFactor`). The general step is `targetForm_of_isUpper`: when `g η` and
`η g` are both upper, `R_g η = g diag (η g)`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- An upper matrix has no strictly lower part. -/
theorem IsUpper.projLt_eq_zero {M : Matrix (Fin n) (Fin n) Q} (hM : IsUpper M) :
    projLt M = 0 := by
  ext i j : 1
  simp only [projLt, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h
  · exact hM i j h
  · rfl

/-- If `g η` and `η g` are upper, then `R_g η = g diag (η g)`. -/
theorem targetForm_of_isUpper {T η : Matrix (Fin n) (Fin n) Q} (hL : IsUpper (T * η))
    (hR : IsUpper (η * T)) : targetForm T η = T * projDiag (η * T) := by
  rw [targetForm_eq, projLe_eq, hR.projLt_eq_zero, hL.projLt_eq_zero, add_zero,
    Matrix.zero_mul, sub_zero]

/-- A diagonal matrix is upper. -/
theorem isUpper_of_diag {D : Matrix (Fin n) (Fin n) Q} (hD : ∀ r c : Fin n, r ≠ c → D r c = 0) :
    IsUpper D := fun r c h => hD r c (ne_of_gt h)

/-- `P_{w₀} D P_{w₀}` is diagonal for diagonal `D`. -/
theorem permBlock_rev_conj_diag {D : Matrix (Fin n) (Fin n) Q}
    (hD : ∀ r c : Fin n, r ≠ c → D r c = 0) (r c : Fin n) (hrc : r ≠ c) :
    (permBlock Fin.revPerm * D * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) r c = 0 := by
  rw [permBlock_mul_mul_permBlock_apply]
  exact hD _ _ fun he => hrc (by simpa using congrArg Fin.rev he)

/-- **The diagonal factor** (the differential identity). Let `g = U P_{w₀} τ V` with `U, V` upper,
with upper inverses `U'`, `V'`, and `τ` diagonal with inverse `τ'`. For a diagonal `b'` and
`η = V' τ' b' P_{w₀} U'`, the products `g η` and `η g` are upper and `R_g η = g diag (η g)`. -/
theorem targetForm_diagFactor {T U V τ U' V' τ' b' : Matrix (Fin n) (Fin n) Q}
    (hT : T = U * permBlock Fin.revPerm * τ * V) (hU : IsUpper U) (hV : IsUpper V)
    (hU' : IsUpper U') (hV' : IsUpper V') (hUU : U' * U = 1) (hVV : V * V' = 1)
    (hττ : τ * τ' = 1) (hτ : ∀ r c : Fin n, r ≠ c → τ r c = 0)
    (hτ' : ∀ r c : Fin n, r ≠ c → τ' r c = 0) (hb : ∀ r c : Fin n, r ≠ c → b' r c = 0) :
    let η := V' * τ' * b' * permBlock Fin.revPerm * U'
    IsUpper (T * η) ∧ IsUpper (η * T) ∧ targetForm T η = T * projDiag (η * T) := by
  intro η
  have hP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_rev_mul_self
  have eL : T * η = U * (permBlock Fin.revPerm * b' * permBlock Fin.revPerm) * U' := by
    simp only [η, hT, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V V', hVV, Matrix.one_mul, ← Matrix.mul_assoc τ τ', hττ,
      Matrix.one_mul]
  have eR : η * T = V' * (τ' * b' * τ) * V := by
    simp only [η, hT, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (permBlock _)
      (permBlock _), hP, Matrix.one_mul]
  have hL : IsUpper (T * η) := by
    rw [eL]
    exact (hU.mul (isUpper_of_diag (permBlock_rev_conj_diag hb))).mul hU'
  have hR : IsUpper (η * T) := by
    rw [eR]
    refine (hV'.mul ((((isUpper_of_diag hτ').mul (isUpper_of_diag hb))).mul
      (isUpper_of_diag hτ))).mul hV
  exact ⟨hL, hR, targetForm_of_isUpper hL hR⟩

end Counting
