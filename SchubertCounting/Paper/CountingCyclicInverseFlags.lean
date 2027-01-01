module

public import SchubertCounting.Paper.CountingCyclicRotateCharts
public import SchubertCounting.Paper.CountingCyclicFactors

/-! # Recovering the pair of flags before rotation -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- Every solution at the rotated target comes from a pair of flags at the
original target. The new third flag recovers the old second flag. -/
theorem exists_unrotated_isPairSolution {a a' z : Equiv.Perm (Fin n)}
    {g U τ V U' τ' V' F' G' : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hd : ∀ i, g i i ≠ 0)
    (hFac : IsFactor g U τ V) (hFac' : IsFactor (rotatedTarget g U) U' τ' V')
    (hr : IsPairSolution a' (Fin.revPerm * z) (Fin.revPerm * a) (rotatedTarget g U) F' G') :
    ∃ F G, IsPairSolution a a' z g F G ∧ SameFlagPair (rotatedFlagPair g U F) (F', G') := by
  let P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  let D := diagonal fun i => g i i
  let Di := diagonal fun i => (g i i)⁻¹
  let Ti := diagonal fun i => (τ i i)⁻¹
  let F := P * (D * G')
  have hP : P * P = 1 := permBlock_rev_mul_self
  have hτNZ (i : Fin n) : τ i i ≠ 0 := (hFac.2.1.2 i).ne_zero
  have hD : D * Di = 1 := by
    change diagonal (fun i => g i i) * diagonal (fun i => (g i i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))
  have hDi : Di * D = 1 := mul_eq_one_symm hD
  have hτR : τ * Ti = 1 := by
    change τ * diagonal (fun i => (τ i i)⁻¹) = 1
    conv_lhs => rw [eq_diagonal_of hFac.2.1.1]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => by rw [diagonal_apply_eq, mul_inv_cancel₀ (hτNZ i)])
  have hτL : Ti * τ = 1 := mul_eq_one_symm hτR
  have hτI : Ring.inverse τ = Ti := ring_inverse_eq hτR hτL
  have hgUnit : IsUnit g := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ hg, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hU' := (rotatedTarget_factor_parts hg hFac hFac').1
  have hU'τ : U' * τ = τ * V := by
    rw [hU', hτI, Matrix.mul_assoc, hτL, Matrix.mul_one]
  obtain ⟨hrF, hrG, B, hB, hEq⟩ := hr
  obtain ⟨H, hH, hUH⟩ :=
    inRichardson_thirdFlag hFac'.1 hFac'.2.1 hFac'.2.2.1 hFac'.2.2.2 hrF.1 hrG.1 hB hEq
  rw [rev_mul_rev_mul] at hH
  let G := Ti * H
  have hF : InRichardson a z F := by
    have h := inRichardson_rev_mul' (inRichardson_diagonal_mul (fun i => (hd i).isUnit) hrG)
    rwa [rev_mul_rev_mul, rev_mul_rev_mul] at h
  have hG : InRichardson a' z G :=
    inRichardson_diagonal_mul (fun i => (inv_ne_zero (hτNZ i)).isUnit) hH
  have hFactored : U' * H = U' * (τ * (Ring.inverse g * F * B)) := by
    calc
      _ = F' := hUH
      _ = rotatedTarget g U * G' * B := hEq
      _ = _ := by
        change rotTarget (Ring.inverse U) D * G' * B = _
        rw [rotTarget_eq hFac.2.2.2 hFac.1.ringInverse.2.1 (Ring.mul_inverse_cancel g hgUnit),
            ← hU'τ]
        simp only [F, P, Matrix.mul_assoc]
  have hH' := congrArg (fun X => Ring.inverse U' * X) hFactored
  simp only [← Matrix.mul_assoc, hFac'.1.ringInverse.2.1, Matrix.one_mul] at hH'
  obtain ⟨Bi, hBi, -, hBi'⟩ := hB.exists_inv
  have hBack : F = g * G * Bi := by
    change F = g * (Ti * H) * Bi
    rw [hH']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ti τ, hτL, Matrix.one_mul, ← Matrix.mul_assoc g (Ring.inverse g),
      Ring.mul_inverse_cancel g hgUnit, Matrix.one_mul, hBi', Matrix.mul_one]
  refine ⟨F, G, ⟨hF, hG, Bi, hBi, hBack⟩, ⟨B, hB, ?_⟩, ⟨1, inUpperBorel_one, ?_⟩⟩
  · change F' = (P * (Ring.inverse U * F)) * B
    rw [hEq]
    change P * Ring.inverse U * P * D * G' * B = _
    simp only [F, Matrix.mul_assoc]
  · change G' = (Di * (P * F)) * 1
    rw [Matrix.mul_one]
    change G' = Di * (P * (P * (D * G')))
    rw [← Matrix.mul_assoc P P, hP, Matrix.one_mul, ← Matrix.mul_assoc Di D, hDi, Matrix.one_mul]

end Counting
