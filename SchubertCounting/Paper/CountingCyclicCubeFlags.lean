module

public import SchubertCounting.Paper.CountingCyclicCube

/-! # Three rotations of the solution flags -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- After three rotations both flags are the original flags multiplied by the
diagonal quotient that conjugates the target. -/
theorem rotatedFlagPair_three {a a' z : Equiv.Perm (Fin n)}
    {g g₁ g₂ U τ V U₁ τ₁ V₁ U₂ τ₂ V₂ F G : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hd : ∀ i, g i i ≠ 0)
    (h₀ : IsFactor g U τ V) (h₁ : IsFactor g₁ U₁ τ₁ V₁) (h₂ : IsFactor g₂ U₂ τ₂ V₂)
    (hg₁ : g₁ = rotatedTarget g U) (hg₂ : g₂ = rotatedTarget g₁ U₁)
    (hSol : IsPairSolution a a' z g F G) :
    let Δ := τ * diagonal (fun i => (g i i)⁻¹)
    let p₁ := rotatedFlagPair g U F
    let p₂ := rotatedFlagPair g₁ U₁ p₁.1
    SameFlagPair (Δ * F, Δ * G) (rotatedFlagPair g₂ U₂ p₂.1) := by
  let P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  let Di : Matrix (Fin n) (Fin n) K := diagonal fun i => (g i i)⁻¹
  let Δ := τ * Di
  let p₁ := rotatedFlagPair g U F
  let p₂ := rotatedFlagPair g₁ U₁ p₁.1
  have hP : P * P = 1 := permBlock_rev_mul_self
  have hgUnit : IsUnit g := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ hg, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hτleft : Ring.inverse τ * τ = 1 := by
    obtain ⟨Ti, _, hr, hl⟩ := IsDiagUnit.exists_inv h₀.2.1
    rw [ring_inverse_eq hr hl, hl]
  have hU₁ := (rotatedTarget_factor_parts hg h₀ (hg₁ ▸ h₁)).1
  have hLeft : U₁ * τ = τ * V := by rw [hU₁, Matrix.mul_assoc, hτleft, Matrix.mul_one]
  have hRev : P * Ring.inverse U = τ * V * Ring.inverse g :=
    (tau_mul_V_mul_inv h₀.2.2.2 h₀.1.ringInverse.2.1 (Ring.mul_inverse_cancel g hgUnit)).symm
  obtain ⟨-, -, B, hB, he⟩ := hSol
  have hF₂ : p₂.1 = P * (τ * (G * B)) := by
    change P * (Ring.inverse U₁ * (P * (Ring.inverse U * F))) = _
    rw [← Matrix.mul_assoc P (Ring.inverse U), hRev, ← hLeft]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Ring.inverse U₁) U₁, h₁.1.ringInverse.2.1, Matrix.one_mul, he]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Ring.inverse g) g, Ring.inverse_mul_cancel g hgUnit, Matrix.one_mul]
  have hInv₂ := (rotatedTarget_three hg hd h₀ h₁ h₂ hg₁ hg₂).1
  have hF₃ : (rotatedFlagPair g₂ U₂ p₂.1).1 = Δ * F := by
    change P * (Ring.inverse U₂ * p₂.1) = Δ * F
    rw [hInv₂, hF₂, he]
    change P * ((P * Δ * g * Ring.inverse τ * P) * (P * (τ * (G * B)))) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP, Matrix.one_mul, ← Matrix.mul_assoc P P, hP,
      Matrix.one_mul, ← Matrix.mul_assoc (Ring.inverse τ) τ, hτleft, Matrix.one_mul]
  have hDiag₁ (i : Fin n) : g₁ i i = g i i := by
    rw [hg₁]
    exact ((rotTarget_lower h₀.1.ringInverse.1 (D := diagonal fun j => g j j)
      (fun j k h => diagonal_apply_ne _ h)).2 i).trans (diagonal_apply_eq _ i)
  have hDiag₂ (i : Fin n) : g₂ i i = g i i := by
    rw [hg₂]
    exact (((rotTarget_lower h₁.1.ringInverse.1 (D := diagonal fun j => g₁ j j)
      (fun j k h => diagonal_apply_ne _ h)).2 i).trans (diagonal_apply_eq _ i)).trans (hDiag₁ i)
  have hCom : Di * τ = Δ := by
    change (diagonal fun i => (g i i)⁻¹) * τ = τ * diagonal fun i => (g i i)⁻¹
    rw [eq_diagonal_of h₀.2.1.1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_comm _ _)
  have hG₃ : (rotatedFlagPair g₂ U₂ p₂.1).2 = Δ * G * B := by
    change diagonal (fun i => (g₂ i i)⁻¹) * (P * p₂.1) = _
    rw [show (fun i => (g₂ i i)⁻¹) = fun i => (g i i)⁻¹ from
      funext fun i => congrArg Inv.inv (hDiag₂ i), hF₂]
    change Di * (P * (P * (τ * (G * B)))) = _
    rw [← Matrix.mul_assoc P P, hP, Matrix.one_mul, ← Matrix.mul_assoc Di τ, hCom]
    exact (Matrix.mul_assoc Δ G B).symm
  exact ⟨⟨1, inUpperBorel_one, by simpa only [Matrix.mul_one] using hF₃⟩, ⟨B, hB, hG₃⟩⟩

end Counting
