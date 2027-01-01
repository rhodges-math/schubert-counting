module

public import SchubertCounting.Paper.CountingDivisionRingPivotSum
public import SchubertCounting.SkewFields.Systems

/-! # Determinant order over an arbitrary valued division ring -/

@[expose] public section

namespace Counting

open Matrix

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

section Units

variable {m : ℕ}

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- Multiplying by a lower triangular unit on the left adds its pivot sum. -/
theorem divisionRingPivotSum_lower_mul (ν : AddValuation D (WithTop Γ)) {L A : U}
    (hL : ∀ i j, i < j → L.val i j = 0) :
    divisionRingPivotSum ν (L * A) 1 = divisionRingPivotSum ν L 1 + divisionRingPivotSum ν A 1 := by
  simp only [divisionRingPivotSum, divisionRingOrderedPivotValues_mul_lower ν _ hL,
    Pi.add_apply, Finset.sum_add_distrib]

/-- Multiplying by an upper triangular unit on the left adds its pivot sum. -/
theorem divisionRingPivotSum_upper_mul (ν : AddValuation D (WithTop Γ)) {B A : U}
    (hB : IsUpper B.val) :
    divisionRingPivotSum ν (B * A) 1 = divisionRingPivotSum ν B 1 + divisionRingPivotSum ν A 1 := by
  rw [← divisionRingPivotSum_eq_identity ν (B * A) Fin.revPerm,
    ← divisionRingPivotSum_eq_identity ν B Fin.revPerm,
        ← divisionRingPivotSum_eq_identity ν A Fin.revPerm]
  simp only [divisionRingPivotSum, divisionRingPivotValues_rev_mul_upper ν _ hB,
    Pi.add_apply, Finset.sum_add_distrib]

/-- Permuting the rows does not change the pivot sum. -/
theorem divisionRingPivotSum_perm_mul (ν : AddValuation D (WithTop Γ)) (A : U)
    (π : Equiv.Perm (Fin (m + 1))) :
    divisionRingPivotSum ν (permMatrixUnit D (m + 1) π * A) 1 = divisionRingPivotSum ν A 1 := by
  have h := divisionRingOrderedPivotValues_perm_left ν (AddMonoidHom.id Γ) A π⁻¹ 1
  rw [map_inv, inv_inv, mul_one] at h
  unfold divisionRingPivotSum
  rw [h]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π⁻¹, ← divisionRingPivotSum, divisionRingPivotSum_eq_identity]
  rfl

/-- The pivot sum of an upper triangular unit is the sum of the valuations of its diagonal. -/
theorem divisionRingPivotSum_upper_diag (ν : AddValuation D (WithTop Γ)) (B : U)
    (hB : IsUpper B.val) :
    divisionRingPivotSum ν B 1 = ∑ i, val0 ν (B.val i i) := by
  rw [← divisionRingPivotSum_eq_identity ν B Fin.revPerm, divisionRingPivotSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [divisionRingOrderedPivotValues_rev, AddMonoidHom.id_apply]
  have h := bottomPivotValue_perm_upper ν (1 : Equiv.Perm (Fin (m + 1)))
    (inUpperBorel_of_isUnit_upper_division B.isUnit hB) i
  change bottomPivotValue ν (permBlock 1 * B.val) i = val0 ν (B.val i i) at h
  simpa only [permBlock_one, Matrix.one_mul] using h

/-- The identity has pivot sum zero. -/
theorem divisionRingPivotSum_one (ν : AddValuation D (WithTop Γ)) :
    divisionRingPivotSum (m := m) ν 1 1 = 0 := by
  rw [divisionRingPivotSum_upper_diag ν 1 (inUpperBorel_one (n := m + 1) (Q := D)).1]
  simp only [Units.val_one, Matrix.one_apply_eq, val0_one, Finset.sum_const_zero]

/-- The finite pivot sum is additive on products of invertible matrices. -/
theorem divisionRingPivotSum_mul (ν : AddValuation D (WithTop Γ)) (A C : U) :
    divisionRingPivotSum ν (A * C) 1 = divisionRingPivotSum ν A 1 + divisionRingPivotSum ν C 1 := by
  obtain ⟨F, _⟩ := exists_lowerBruhatForm_gaussian A
  have h (T : U) : divisionRingPivotSum ν (A * T) 1 =
      divisionRingPivotSum ν F.lower 1 + divisionRingPivotSum ν F.upper 1 +
        divisionRingPivotSum ν T 1 := by
    have ht : A * T = F.lower * (permMatrixUnit D (m + 1) F.perm * (F.upper * T)) := by
      simpa only [mul_assoc] using congrArg (· * T) F.factor_eq
    rw [ht, divisionRingPivotSum_lower_mul ν F.lowerUni.1, divisionRingPivotSum_perm_mul,
      divisionRingPivotSum_upper_mul ν F.upperBorel.1, add_assoc]
  have hA := h 1
  simp only [mul_one, divisionRingPivotSum_one, add_zero] at hA
  rw [h C, hA]

end Units

variable {n : ℕ}

/-- A singular square has infinite determinant order. An invertible square has the
sum of its Gaussian pivot values, in any row order. -/
noncomputable def divisionRingDetOrder (ν : AddValuation D (WithTop Γ))
    (A : Matrix (Fin n) (Fin n) D) : WithTop Γ := by
  classical
  exact if IsUnit A then
      (↑(∑ i : Fin n, leadingRowValue ν (gaussianClearRow A i.val i)) : WithTop Γ)
    else ⊤

/-- Determinant order is infinite exactly on the singular matrices. -/
theorem divisionRingDetOrder_eq_top_iff (ν : AddValuation D (WithTop Γ))
    (A : Matrix (Fin n) (Fin n) D) :
    divisionRingDetOrder ν A = ⊤ ↔ ¬ IsUnit A := by
  classical
  by_cases h : IsUnit A <;> simp [divisionRingDetOrder, h]

/-- The determinant order of a unit is its pivot sum in any order. -/
theorem divisionRingDetOrder_eq_pivotSum {m : ℕ} (ν : AddValuation D (WithTop Γ))
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ) (π : Equiv.Perm (Fin (m + 1))) :
    divisionRingDetOrder ν A.val = ↑(divisionRingPivotSum ν A π) := by
  classical
  rw [divisionRingDetOrder, ite_eq_left A.isUnit, divisionRingPivotSum_eq_identity,
    divisionRingPivotSum_eq_rowList]
  change (↑(∑ i : Fin (m + 1), leadingRowValue ν (gaussianClearRow A.val i.val i)) : WithTop Γ) =
    ↑(rowPivotSum ν ⊥ (List.ofFn A.val.row))
  rw [(gaussianRowList_pivotSum ν A.val A.isUnit).2]

/-- The empty matrix has determinant order zero. -/
theorem divisionRingDetOrder_empty (ν : AddValuation D (WithTop Γ)) (A : Matrix (Fin 0) (Fin 0) D) :
    divisionRingDetOrder ν A = 0 := by
  classical
  rw [divisionRingDetOrder, ite_eq_left (isUnit_of_subsingleton A)]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, WithTop.coe_zero]

private theorem divisionRingMatrix_isUnit_mul_iff {A B : Matrix (Fin n) (Fin n) D} :
    IsUnit (A * B) ↔ IsUnit A ∧ IsUnit B := by
  refine ⟨fun h => ?_, fun h => h.1.mul h.2⟩
  have hB : IsUnit B := (SkewFields.isUnit_iff_mulVec_eq_zero _).mpr fun v hv =>
    (SkewFields.isUnit_iff_mulVec_eq_zero _).mp h v (by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  exact ⟨(hB.unit.isUnit_mul_units A).mp (by rwa [hB.unit_spec]), hB⟩

/-- Determinant order is additive under multiplication, including singular squares. -/
theorem divisionRingDetOrder_mul (ν : AddValuation D (WithTop Γ)) (A B : Matrix (Fin n) (Fin n) D) :
    divisionRingDetOrder ν (A * B) = divisionRingDetOrder ν A + divisionRingDetOrder ν B := by
  classical
  cases n with
  | zero => simp only [divisionRingDetOrder_empty, zero_add]
  | succ m =>
    by_cases hA : IsUnit A
    · by_cases hB : IsUnit B
      · obtain ⟨A, rfl⟩ := hA
        obtain ⟨B, rfl⟩ := hB
        rw [← Units.val_mul, divisionRingDetOrder_eq_pivotSum ν (A * B) 1,
          divisionRingDetOrder_eq_pivotSum ν A 1, divisionRingDetOrder_eq_pivotSum ν B 1,
          divisionRingPivotSum_mul, WithTop.coe_add]
      · rw [(divisionRingDetOrder_eq_top_iff ν B).mpr hB,
          (divisionRingDetOrder_eq_top_iff ν (A * B)).mpr
            (fun h => hB (divisionRingMatrix_isUnit_mul_iff.mp h).2), WithTop.add_top]
    · rw [(divisionRingDetOrder_eq_top_iff ν A).mpr hA,
        (divisionRingDetOrder_eq_top_iff ν (A * B)).mpr
          (fun h => hA (divisionRingMatrix_isUnit_mul_iff.mp h).1), WithTop.top_add]

end Counting
