module

public import SchubertCounting.Paper.CountingCyclicFactors

/-! # Three changes of reference flags -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- Three successive rotations give the original target conjugated by the quotient of
the opposite diagonal and the target diagonal. The same calculation gives the
inverse left factor before the third rotation. -/
theorem rotatedTarget_three {g g₁ g₂ U τ V U₁ τ₁ V₁ U₂ τ₂ V₂ : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hd : ∀ i, g i i ≠ 0)
    (h₀ : IsFactor g U τ V) (h₁ : IsFactor g₁ U₁ τ₁ V₁) (h₂ : IsFactor g₂ U₂ τ₂ V₂)
    (hg₁ : g₁ = rotatedTarget g U) (hg₂ : g₂ = rotatedTarget g₁ U₁) :
    let Δ := τ * diagonal (fun i => (g i i)⁻¹)
    Ring.inverse U₂ = permBlock Fin.revPerm * Δ * g * Ring.inverse τ * permBlock Fin.revPerm ∧
      rotatedTarget g₂ U₂ = Δ * g * Ring.inverse Δ := by
  subst g₁
  subst g₂
  let P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  let D : Matrix (Fin n) (Fin n) K := diagonal fun i => g i i
  let Di : Matrix (Fin n) (Fin n) K := diagonal fun i => (g i i)⁻¹
  let Δ := τ * Di
  let τi := Ring.inverse τ
  have hP : P * P = 1 := permBlock_rev_mul_self
  have hDDi : D * Di = 1 := by
    change diagonal (fun i => g i i) * diagonal (fun i => (g i i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))
  have hDiD : Di * D = 1 := mul_eq_one_symm hDDi
  have hgUnit : IsUnit g := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ hg, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hτright : τ * τi = 1 := by
    obtain ⟨T, _, hr, hl⟩ := IsDiagUnit.exists_inv h₀.2.1
    change τ * Ring.inverse τ = 1
    rw [ring_inverse_eq hr hl, hr]
  have h₁right := (rotatedTarget_factor_parts hg h₀ h₁).2
  have hτ₁ := rotatedTarget_factor_diagonal hg hd h₀ h₁
  have hLow₁ : IsLowerTri (rotatedTarget g U) :=
    (rotTarget_lower h₀.1.ringInverse.1 (D := D) (fun i j h => diagonal_apply_ne _ h)).1
  have hU₂ := (rotatedTarget_factor_parts hLow₁ h₁ h₂).1
  have hKey : Ring.inverse τ₁ * (P * Δ) = Di * P := by
    obtain ⟨T, _, hr, hl⟩ := IsDiagUnit.exists_inv h₁.2.1
    have hCancel : τ₁ * (Di * P) = P * Δ := by
      calc
        _ = P * Δ * P * (D * Di) * P := by rw [hτ₁]; simp only [D, Di, Δ, P, Matrix.mul_assoc]
        _ = _ := by rw [hDDi, Matrix.mul_one, Matrix.mul_assoc (P * Δ), hP, Matrix.mul_one]
    rw [← hCancel, ← Matrix.mul_assoc, ring_inverse_eq hr hl, hl, Matrix.one_mul]
  have hInv₂ : Ring.inverse U₂ = P * Δ * g * τi * P := by
    have hProd : U₂ * (P * Δ * g * τi * P) = 1 := by
      calc
        _ = (τ₁ * V₁) * ((Ring.inverse τ₁ * (P * Δ)) * (g * τi * P)) := by
          rw [hU₂]
          simp only [Matrix.mul_assoc]
        _ = (P * τ * Ring.inverse g * P * D) * ((Di * P) * (g * τi * P)) := by
          simp only [hKey, h₁right, rotRight, P, D]
        _ = 1 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D Di, hDDi, Matrix.one_mul, ← Matrix.mul_assoc P P, hP,
            Matrix.one_mul, ← Matrix.mul_assoc (Ring.inverse g) g, Ring.inverse_mul_cancel _ hgUnit,
            Matrix.one_mul, ← Matrix.mul_assoc τ τi, hτright, Matrix.one_mul, hP]
    exact ring_inverse_eq hProd (mul_eq_one_symm hProd)
  have hDiag₁ (i : Fin n) : rotatedTarget g U i i = g i i :=
    ((rotTarget_lower h₀.1.ringInverse.1 (D := D) (fun i j h => diagonal_apply_ne _ h)).2 i).trans
      (diagonal_apply_eq _ i)
  have hDiag₂ (i : Fin n) : rotatedTarget (rotatedTarget g U) U₁ i i = g i i :=
    (((rotTarget_lower h₁.1.ringInverse.1 (D := diagonal fun i => rotatedTarget g U i i)
      (fun i j h => diagonal_apply_ne _ h)).2 i).trans (diagonal_apply_eq _ i)).trans (hDiag₁ i)
  have hInvΔ : Ring.inverse Δ = τi * D := by
    have hX : Δ * (D * τi) = 1 := by
      change (τ * Di) * (D * τi) = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Di, hDiD, Matrix.one_mul, hτright]
    rw [ring_inverse_eq hX (mul_eq_one_symm hX)]
    obtain ⟨T, hT, hr, hl⟩ := IsDiagUnit.exists_inv h₀.2.1
    change D * Ring.inverse τ = Ring.inverse τ * D
    rw [ring_inverse_eq hr hl, eq_diagonal_of hT]
    simp only [D, Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_comm _ _)
  refine ⟨hInv₂, ?_⟩
  change P * Ring.inverse U₂ * P * diagonal (fun i => rotatedTarget (rotatedTarget g U) U₁ i i) =
    Δ * g * Ring.inverse Δ
  rw [funext hDiag₂, hInv₂, hInvΔ]
  change P * (P * Δ * g * τi * P) * P * D = Δ * g * (τi * D)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P, hP, Matrix.one_mul, ← Matrix.mul_assoc P P, hP, Matrix.one_mul]

end Counting
