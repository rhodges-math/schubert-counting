module

public import SchubertCounting.Paper.CountingTriangleLatticeFields
public import SchubertCounting.Paper.CountingCyclicFactors

/-! # Rational target recovery in the backstep frame -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The target in the inverse rotation from the backstep construction. -/
noncomputable def backwardRotationTarget (g U : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  permBlock Fin.revPerm * Ring.inverse g * U

private theorem lowerTarget_isUnit {g : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hd : ∀ i, g i i ≠ 0) : IsUnit g := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular g hg, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

private theorem inverseRotation_monoid {M : Type*} [MonoidWithZero M]
    (J g U : M) (hJ : J * J = 1) (hgu : IsUnit g) (hU : IsUnit U) :
    IsUnit (J * Ring.inverse g * U) ∧ g = U * Ring.inverse (J * Ring.inverse g * U) * J := by
  have hgu₁ := Ring.mul_inverse_cancel g hgu
  have hgu₂ := Ring.inverse_mul_cancel g hgu
  have hU₁ := Ring.mul_inverse_cancel U hU
  have hU₂ := Ring.inverse_mul_cancel U hU
  let B := J * Ring.inverse g * U
  let B' := Ring.inverse U * g * J
  have hBB' : B * B' = 1 := by
    calc
      B * B' = J * (Ring.inverse g * ((U * Ring.inverse U) * g)) * J := by
        simp only [B, B', mul_assoc]
      _ = 1 := by rw [hU₁, one_mul, hgu₂, mul_one, hJ]
  have hB'B : B' * B = 1 := by
    calc
      B' * B = Ring.inverse U * (g * (J * J) * Ring.inverse g) * U := by
        simp only [B, B', mul_assoc]
      _ = 1 := by rw [hJ, mul_one, hgu₁, mul_one, hU₂]
  have hBinv : Ring.inverse B = B' := ring_inverse_eq hBB' hB'B
  refine ⟨⟨⟨B, B', hBB', hB'B⟩, rfl⟩, ?_⟩
  change g = U * Ring.inverse B * J
  rw [hBinv]
  calc
    g = (U * Ring.inverse U) * g * (J * J) := by rw [hU₁, hJ, one_mul, mul_one]
    _ = U * B' * J := by simp only [B', mul_assoc]

/-- The forward normalization inverts the inverse-rotation target. -/
theorem backwardRotation_inverse {g U : Matrix (Fin n) (Fin n) K}
    (hgu : IsUnit g) (hU : IsUnit U) :
    let J : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
    let B := backwardRotationTarget g U
    IsUnit B ∧ g = U * Ring.inverse B * J :=
  inverseRotation_monoid (permBlock Fin.revPerm) g U permBlock_rev_mul_self hgu hU

/-- The inverse rotation has the opposite factors prescribed by the backstep formula. -/
theorem backwardRotation_opposite_factor {g U : Matrix (Fin n) (Fin n) K} (hU : IsUpperUni U)
    (hg : IsLowerTri g) (hd : ∀ i, g i i ≠ 0) :
    let J : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
    let D : Matrix (Fin n) (Fin n) K := diagonal (fun i => g i i)
    let D' : Matrix (Fin n) (Fin n) K := diagonal (fun i => (g i i)⁻¹)
    let B := backwardRotationTarget g U
    IsFactor B (J * (Ring.inverse g * D) * J) D' U := by
  intro J D D' B
  have hJ : J * J = 1 := permBlock_rev_mul_self
  have hgu := lowerTarget_isUnit hg hd
  have hgu₁ := Ring.mul_inverse_cancel g hgu
  have hgu₂ := Ring.inverse_mul_cancel g hgu
  have hGi : IsLowerTri (Ring.inverse g) := IsLowerTri.inv_lower hg hgu₁
  have hD : D * D' = 1 := by
    rw [show D * D' = diagonal (fun i => g i i * (g i i)⁻¹) from Matrix.diagonal_mul_diagonal _ _]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))
  have hD' : IsDiagUnit D' := by
    refine ⟨fun i j h => diagonal_apply_ne _ h, fun i => ?_⟩
    change IsUnit (diagonal (fun i => (g i i)⁻¹) i i)
    rw [diagonal_apply_eq]
    exact (inv_ne_zero (hd i)).isUnit
  have hGD : IsLowerUni (Ring.inverse g * D) := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change (Ring.inverse g * diagonal (fun i => g i i)) i j = 0
      rw [Matrix.mul_diagonal, hGi i j hij, zero_mul]
    · have h := congrFun (congrFun hgu₂ i) i
      change (Ring.inverse g * g) i i = (1 : Matrix (Fin n) (Fin n) K) i i at h
      rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq] at h
      · change (Ring.inverse g * diagonal (fun i => g i i)) i i = _
        rw [Matrix.mul_diagonal]
        exact h
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hji | hij
        · rw [hg j i hji, mul_zero]
        · rw [hGi i j hij, zero_mul]
      · simp
  have hRep : B = J * (Ring.inverse g * D) * J * J * D' * U := by
    calc
      B = J * (Ring.inverse g * (D * (J * J) * D')) * U := by
        rw [hJ, Matrix.mul_one, hD, Matrix.mul_one]
        rfl
      _ = _ := by simp only [Matrix.mul_assoc]
  exact ⟨hGD.rev_conj, hD', hU, hRep⟩

/-- The inverse rotation's factors and the rational inverse of its target map. -/
theorem backwardRotation_factors {g U Λ V : Matrix (Fin n) (Fin n) K} (hF : IsFactor g U Λ V)
    (hg : IsLowerTri g) (hd : ∀ i, g i i ≠ 0) :
    let J : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
    let D : Matrix (Fin n) (Fin n) K := diagonal (fun i => g i i)
    let D' : Matrix (Fin n) (Fin n) K := diagonal (fun i => (g i i)⁻¹)
    let B := backwardRotationTarget g U
    IsFactor B (J * (Ring.inverse g * D) * J) D' U ∧
      IsUnit B ∧ g = U * Ring.inverse B * J :=
  ⟨backwardRotation_opposite_factor hF.1 hg hd,
    backwardRotation_inverse (lowerTarget_isUnit hg hd) hF.1.isUnit⟩

/-- The inverse-rotation target is the reverse conjugate of the inverse upper
factor times the inverse opposite diagonal. -/
theorem backwardRotation_eq_inverse_factors {g U Λ V : Matrix (Fin n) (Fin n) K}
    (hF : IsFactor g U Λ V) :
    let J : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
    backwardRotationTarget g U = J * (Ring.inverse V * Ring.inverse Λ) * J := by
  intro J
  have hJ : J * J = 1 := permBlock_rev_mul_self
  have hJinv : Ring.inverse J = J := ring_inverse_eq hJ hJ
  have hU := hF.1.isUnit
  obtain ⟨Λi, _, hΛr, hΛl⟩ := IsDiagUnit.exists_inv hF.2.1
  have hΛu : IsUnit Λ := ⟨⟨Λ, Λi, hΛr, hΛl⟩, rfl⟩
  have hGi : Ring.inverse g = Ring.inverse V * (Ring.inverse Λ * (J * Ring.inverse U)) := by
    rw [hF.2.2.2,
      Ring.inverse_mul (a := U * J * Λ) (b := V) (.inr hF.2.2.1.isUnit),
      Ring.inverse_mul (a := U * J) (b := Λ) (.inr hΛu),
      Ring.inverse_mul (a := U) (b := J) (.inl hU), hJinv]
  change J * Ring.inverse g * U = _
  rw [hGi]
  simp only [Matrix.mul_assoc, Ring.inverse_mul_cancel U hU, Matrix.mul_one]

/-- The explicitly normalized inverse-rotation target is lower triangular. -/
theorem backwardRotation_lower {g U Λ V : Matrix (Fin n) (Fin n) K} (hF : IsFactor g U Λ V) :
    IsLowerTri (backwardRotationTarget g U) := by
  let J : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  obtain ⟨Λi, hΛi, hΛr, hΛl⟩ := IsDiagUnit.exists_inv hF.2.1
  have hΛ : Ring.inverse Λ = Λi := ring_inverse_eq hΛr hΛl
  have hV : IsUpper (Ring.inverse V) := hF.2.2.1.ringInverse.1.1
  have hU : IsUpper (Ring.inverse V * Λi) := hV.mul (fun i j h => hΛi i j h.ne.symm)
  rw [backwardRotation_eq_inverse_factors hF, hΛ]
  intro i j hij
  rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm]
  exact hU _ _ (by simpa using hij)

/-- Matrix multiplication preserves a common intermediate field of entries. -/
theorem matrix_entries_mul_mem_intermediate {E : IntermediateField k K}
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) :
    ∀ i j, (A * B) i j ∈ E := by
  intro i j
  rw [Matrix.mul_apply]
  exact E.sum_mem fun l _ => E.mul_mem (hA i l) (hB l j)

/-- The entries of a permutation matrix lie in every intermediate field. -/
theorem permBlock_entries_mem_intermediate (E : IntermediateField k K) (ρ : Equiv.Perm (Fin n)) :
    ∀ i j, (permBlock ρ : Matrix (Fin n) (Fin n) K) i j ∈ E := by
  intro i j
  rw [permBlock_apply]
  split_ifs
  · exact E.one_mem
  · exact E.zero_mem

end Counting
