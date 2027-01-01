module

public import SchubertCounting.Paper.CountingCyclicFactors
public import SchubertCounting.Paper.CountingGenericCountScheme
public import SchubertCounting.Paper.CountingValueLatticeBackstepFrame
public import SchubertCounting.Paper.CountingWeightFormulaAllFields

/-! # The fields of a forward rotation -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {n : ℕ} {K : Type} [Field K]

local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The forward target remains lower triangular and has the original diagonal. -/
theorem rotatedTarget_lower_diagonal {g U : Mat K} (hU : IsUpperUni U) :
    IsLowerTri (rotatedTarget g U) ∧ ∀ i, rotatedTarget g U i i = g i i := by
  simpa only [rotatedTarget, Matrix.diagonal_apply_eq] using
    (rotTarget_lower hU.ringInverse.1
      (D := diagonal fun i => g i i) fun _ _ hij => diagonal_apply_ne _ hij)

private theorem diagonal_inverse_pair {g : Mat K} (hd : ∀ i, g i i ≠ 0) :
    (diagonal (fun i => g i i) * diagonal (fun i => (g i i)⁻¹) : Mat K) = 1 ∧
    (diagonal (fun i => (g i i)⁻¹) * diagonal (fun i => g i i) : Mat K) = 1 := by
  constructor
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hd i))

/-- The new target admits the opposite factorization over the same field. -/
theorem exists_factor_rotatedTarget {g U τ V : Mat K} (hg : IsLowerTri g)
    (hd : ∀ i, g i i ≠ 0) (hF : IsFactor g U τ V) :
    ∃ U' τ' V', IsFactor (rotatedTarget g U) U' τ' V' := by
  obtain ⟨τi, hτi, hτr, hτl⟩ := IsDiagUnit.exists_inv hF.2.1
  let D : Mat K := diagonal fun i => g i i
  let Di : Mat K := diagonal fun i => (g i i)⁻¹
  obtain ⟨hDDi, hDiD⟩ := diagonal_inverse_pair hd
  have hDu : IsUnit D := ⟨⟨D, Di, hDDi, hDiD⟩, rfl⟩
  have hτu : IsUnit τ := ⟨⟨τ, τi, hτr, hτl⟩, rfl⟩
  have hgu := lowerTarget_isUnit g hg hd
  have hGi := Ring.mul_inverse_cancel g hgu
  let B := rotRight τ (Ring.inverse g) D
  have hB : IsUpper B :=
    isUpper_rotRight hF.2.1.1 (IsLowerTri.inv_lower hg hGi) fun _ _ hij =>
      diagonal_apply_ne _ hij
  have hBu : IsUnit B :=
    (((isUnit_permBlock_rev.mul hτu).mul hgu.ringInverse).mul isUnit_permBlock_rev).mul hDu
  have hDB : ∀ i, B i i ≠ 0 := by
    have hdet := ((Matrix.isUnit_iff_isUnit_det B).mp hBu).ne_zero
    rw [Matrix.det_of_isUpperTriangular (fun {i j} hij => hB i j hij)] at hdet
    exact fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ _)
  have hU' := isUpperUni_diag_conj hF.2.1 hτi hτr hF.2.2.1
  have hRot : rotatedTarget g U = (τ * V * τi) * permBlock Fin.revPerm * B :=
    rotTarget_factor hF.2.2.2 hF.1.ringInverse.2.1 hGi hτl
  apply exists_thirdFlag_factor
  rw [hRot]
  exact bottomLeftMinor_ne_zero hU' hB hDB

variable {k : Type} [Field k] [Algebra k K]

private theorem lower_entries_mem {g : Mat K} {E : IntermediateField k K}
    (hg : IsLowerTri g) (hm : ∀ p : LowerPos n, g p.row p.col ∈ E) :
    ∀ i j, g i j ∈ E := by
  intro i j
  by_cases hij : j ≤ i
  · exact hm (LowerPos.mk i j hij)
  · rw [hg i j (lt_of_not_ge hij)]
    exact E.zero_mem

private theorem diagonal_entries_mem {E : IntermediateField k K} {d : Fin n → K}
    (hd : ∀ i, d i ∈ E) : ∀ i j, (diagonal d) i j ∈ E := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq] using hd i
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact E.zero_mem

/-- The forward target (J U^{-1} J D) generates the same field as the original target. -/
theorem rotatedTarget_field_eq {g U τ V : Mat K} (hg : IsLowerTri g)
    (hd : ∀ i, g i i ≠ 0) (hF : IsFactor g U τ V) :
    chartTargetField (k := k) (rotatedTarget g U) = chartTargetField g := by
  obtain ⟨U', τ', V', hF'⟩ := exists_factor_rotatedTarget hg hd hF
  let g' := rotatedTarget g U
  let E := chartTargetField (k := k) g
  let E' := chartTargetField (k := k) g'
  have hgE := lower_entries_mem hg
    (E := E) fun p => IntermediateField.subset_adjoin k _ ⟨p, rfl⟩
  obtain ⟨hg'L, hdiag⟩ := rotatedTarget_lower_diagonal hF.1
  have hg'E' := lower_entries_mem hg'L
    (E := E') fun p => IntermediateField.subset_adjoin k _ ⟨p, rfl⟩
  let P : Mat K := permBlock Fin.revPerm
  let D : Mat K := diagonal fun i => g i i
  let Di : Mat K := diagonal fun i => (g i i)⁻¹
  have hP : P * P = 1 := permBlock_rev_mul_self
  obtain ⟨hDDi, hDiD⟩ := diagonal_inverse_pair hd
  change D * Di = 1 at hDDi
  change Di * D = 1 at hDiD
  have hmD : ∀ i j, D i j ∈ E := diagonal_entries_mem fun i => hgE i i
  have hmU := (hF.entries_mem_intermediate hgE).1
  have hmUi := ringInverse_entries_mem_intermediate hF.1.isUnit hmU
  have hmP := permBlock_entries_mem_intermediate (n := n) E Fin.revPerm
  have hforward : ∀ i j, g' i j ∈ E :=
    matrix_entries_mul_mem_intermediate
      (matrix_entries_mul_mem_intermediate (matrix_entries_mul_mem_intermediate hmP hmUi) hmP) hmD
  have hmD' : ∀ i j, D i j ∈ E' := diagonal_entries_mem fun i => hdiag i ▸ hg'E' i i
  have hmDi' : ∀ i j, Di i j ∈ E' := diagonal_entries_mem fun i =>
    E'.inv_mem (hdiag i ▸ hg'E' i i)
  have hmP' := permBlock_entries_mem_intermediate (n := n) E' Fin.revPerm
  obtain ⟨-, hmτ', hmV'⟩ := hF'.entries_mem_intermediate hg'E'
  have hτ' : τ' = P * (τ * Di) * P * D := rotatedTarget_factor_diagonal hg hd hF hF'
  have hτ : P * τ' * Di * P * D = τ := by
    rw [hτ']
    calc
      _ = (P * P) * τ * Di * P * (D * Di) * P * D := by simp only [Matrix.mul_assoc]
      _ = τ * Di * (P * P) * D :=
          by rw [hP, hDDi, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc (τ * Di), hP]
      _ = τ := by rw [hP, Matrix.mul_one, Matrix.mul_assoc, hDiD, Matrix.mul_one]
  have hmτ : ∀ i j, τ i j ∈ E' := fun i j => by
    rw [← hτ]
    exact matrix_entries_mul_mem_intermediate
      (matrix_entries_mul_mem_intermediate
        (matrix_entries_mul_mem_intermediate (matrix_entries_mul_mem_intermediate hmP' hmτ') hmDi')
            hmP')
      hmD' i j
  obtain ⟨τi, _, hτr, hτl⟩ := IsDiagUnit.exists_inv hF.2.1
  have hτu : IsUnit τ := ⟨⟨τ, τi, hτr, hτl⟩, rfl⟩
  have hRight : τ' * V' = P * τ * Ring.inverse g * P * D :=
    (rotatedTarget_factor_parts hg hF hF').2
  have hGi : Ring.inverse τ * P * (τ' * V') * Di * P = Ring.inverse g := by
    rw [hRight]
    calc
      _ = Ring.inverse τ * (P * P) * τ * Ring.inverse g * P * (D * Di) * P := by
        simp only [Matrix.mul_assoc]
      _ = (Ring.inverse τ * τ) * Ring.inverse g * (P * P) := by
        rw [hP, hDDi, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc (_ * Ring.inverse g), hP]
      _ = Ring.inverse g := by
        rw [Ring.inverse_mul_cancel τ hτu, hP, Matrix.one_mul, Matrix.mul_one]
  have hmGi : ∀ i j, Ring.inverse g i j ∈ E' := fun i j => by
    rw [← hGi]
    exact matrix_entries_mul_mem_intermediate
      (matrix_entries_mul_mem_intermediate
        (matrix_entries_mul_mem_intermediate
          (matrix_entries_mul_mem_intermediate (ringInverse_entries_mem_intermediate hτu hmτ) hmP')
          (matrix_entries_mul_mem_intermediate hmτ' hmV')) hmDi') hmP' i j
  have hgu := lowerTarget_isUnit g hg hd
  have hInv : Ring.inverse (Ring.inverse g) = g :=
    ring_inverse_eq (Ring.inverse_mul_cancel g hgu) (Ring.mul_inverse_cancel g hgu)
  have hreverse : ∀ i j, g i j ∈ E' := by
    simpa only [hInv] using ringInverse_entries_mem_intermediate hgu.ringInverse hmGi
  exact le_antisymm
    (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨p, rfl⟩; exact hforward p.row p.col))
    (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨p, rfl⟩; exact hreverse p.row p.col))

end Counting
