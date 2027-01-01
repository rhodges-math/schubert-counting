module

public import SchubertCounting.Paper.CountingCyclicFlagRotation
public import SchubertCounting.Paper.CountingPerturbRowsFlag
public import SchubertCounting.Paper.CountingDifferentialExistSolve
public import SchubertCounting.Paper.CountingDifferentialSystem

/-! # The factors after one change of reference flags -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

private theorem factor_isUnit {g U τ V : Matrix (Fin n) (Fin n) K} (hFac : IsFactor g U τ V) :
    IsUnit g := by
  obtain ⟨τi, _, hτl, hτr⟩ := IsDiagUnit.exists_inv hFac.2.1
  have hτ : IsUnit τ := ⟨⟨τ, τi, hτl, hτr⟩, rfl⟩
  rw [hFac.2.2.2]
  exact ((hFac.1.isUnit.mul isUnit_permBlock_rev).mul hτ).mul hFac.2.2.1.isUnit

/-- The left and upper-right factors after rotation are the two factors in the
explicit expression for the rotated target. -/
theorem rotatedTarget_factor_parts {g U τ V U' τ' V' : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hFac : IsFactor g U τ V)
    (hFac' : IsFactor (rotatedTarget g U) U' τ' V') :
    U' = τ * V * Ring.inverse τ ∧
      τ' * V' = rotRight τ (Ring.inverse g) (diagonal fun i => g i i) := by
  obtain ⟨τi, hτi, hτr, hτl⟩ := IsDiagUnit.exists_inv hFac.2.1
  have hτInv : Ring.inverse τ = τi := ring_inverse_eq hτr hτl
  have hGi := Ring.mul_inverse_cancel g (factor_isUnit hFac)
  have hGIl := IsLowerTri.inv_lower hg hGi
  let P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  let B := rotRight τ (Ring.inverse g) (diagonal fun i => g i i)
  have hB : IsUpper B := isUpper_rotRight hFac.2.1.1 hGIl fun i j h => diagonal_apply_ne _ h
  have hEq : U' * P * (τ' * V') = τ * V * τi * P * B := by
    calc
      _ = rotatedTarget g U := (mul_eq_upperUni_mul_permBlock hFac'.2.2.2).symm
      _ = _ := rotTarget_factor hFac.2.2.2 hFac.1.ringInverse.2.1 hGi hτl
  have hU' : U' = τ * V * τi := upperUni_eq_of_factor hFac'.1
    (isUpperUni_diag_conj hFac.2.1 hτi hτr hFac.2.2.1)
    (hFac'.2.1.inUpperBorel.mul hFac'.2.2.1.inUpperBorel) hB hEq
  refine ⟨hτInv.symm ▸ hU', ?_⟩
  rw [← hU'] at hEq
  have h := congrArg (fun A => Ring.inverse U' * A) hEq
  simp only [← Matrix.mul_assoc, hFac'.1.ringInverse.2.1, Matrix.one_mul] at h
  have h' := congrArg (fun A => P * A) h
  have hP : P * P = 1 := permBlock_rev_mul_self
  simpa only [← Matrix.mul_assoc, hP, Matrix.one_mul] using h'

private theorem ringInverse_lower_diagonal {g : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hUnit : IsUnit g) (hnz : ∀ i, g i i ≠ 0) (i : Fin n) :
    Ring.inverse g i i = (g i i)⁻¹ := by
  have h := Ring.mul_inverse_cancel g hUnit
  have hL := IsLowerTri.inv_lower hg h
  have hi := congrFun (congrFun h i) i
  change (g * Ring.inverse g) i i = (1 : Matrix (Fin n) (Fin n) K) i i at hi
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq] at hi
  · rw [← one_div, eq_div_iff (hnz i), mul_comm]
    exact hi
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hji | hij
    · rw [hL j i hji, mul_zero]
    · rw [hg i j hij, zero_mul]
  · simp

/-- The next opposite diagonal is the conjugate of the quotient by the target
diagonal, followed by the same target diagonal. -/
theorem rotatedTarget_factor_diagonal {g U τ V U' τ' V' : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hnz : ∀ i, g i i ≠ 0) (hFac : IsFactor g U τ V)
    (hFac' : IsFactor (rotatedTarget g U) U' τ' V') :
    τ' = permBlock Fin.revPerm * (τ * diagonal fun i => (g i i)⁻¹) *
      permBlock Fin.revPerm * diagonal (fun i => g i i) := by
  let P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  let D : Matrix (Fin n) (Fin n) K := diagonal fun i => g i i
  let Di : Matrix (Fin n) (Fin n) K := diagonal fun i => (g i i)⁻¹
  have hRight := (rotatedTarget_factor_parts hg hFac hFac').2
  change τ' = P * (τ * Di) * P * D
  ext i j
  by_cases hij : i = j
  · subst j
    have hi := congrFun (congrFun hRight i) i
    change (τ' * V') i i = rotRight τ (Ring.inverse g) D i i at hi
    rw [IsUpper.mul_apply_self hFac'.2.1.inUpperBorel.1 hFac'.2.2.1.1,
      hFac'.2.2.1.2, mul_one] at hi
    rw [hi, rotRight, show P * τ * Ring.inverse g * P = P * (τ * Ring.inverse g) * P by
      simp only [Matrix.mul_assoc]]
    simp only [D, Matrix.mul_diagonal, P, rev_conj_apply]
    have hDiag : (τ * Ring.inverse g) i.rev i.rev = τ i.rev i.rev * (g i.rev i.rev)⁻¹ := by
      rw [eq_diagonal_of hFac.2.1.1, Matrix.diagonal_mul]
      simp only [Matrix.diagonal_apply_eq]
      exact congrArg (τ i.rev i.rev * ·)
          (ringInverse_lower_diagonal hg (factor_isUnit hFac) hnz i.rev)
    rw [hDiag]
    simp only [Di, Matrix.mul_diagonal]
  · have hrev : i.rev ≠ j.rev := fun he => hij (Fin.rev_injective he)
    rw [hFac'.2.1.1 _ _ hij]
    simp only [D, Matrix.mul_diagonal, P, rev_conj_apply, Di, hFac.2.1.1 _ _ hrev, zero_mul]

end Counting
