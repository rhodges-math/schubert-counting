module

public import SchubertCounting.Paper.CountingValuedRootScaleTensor
public import SchubertCounting.Paper.CountingSpanDiagConjLift
public import SchubertCounting.Paper.CountingValuedRootLiftOne

/-! # The lifted rank-one identity for any nonzero parameter -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The lower simple-root lift is the product of the upper factors and permutation lift,
with the tensor square of the value of the parameter added. -/
theorem rowLowerLift_simple_factor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (i : Fin m) {q : K} (hq : q ≠ 0) :
    rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i q) =
      rowTensorTranslation (ψ (val0 ν q) ⊗ₜ[ℚ] ψ (val0 ν q)) *
        (rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i q⁻¹) *
          rowUpperLift ν ψ (simpleDiagonalUnit (n := m + 1) i hq) *
          rowSwapPerm (n := m + 1) ν ψ i * rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i q⁻¹)) :=
  by
  let S := simpleRescaleUnit (n := m + 1) i hq
  let P := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)
  let U := simpleUpperUnit (n := m + 1) i (1 : K)
  let Uq := simpleUpperUnit (n := m + 1) i q⁻¹
  let D := simpleDiagonalUnit (n := m + 1) i (one_ne_zero : (1 : K) ≠ 0)
  let Dq := simpleDiagonalUnit (n := m + 1) i hq
  let E := P * S⁻¹ * P
  let Z := rowUpperLift ν ψ S
  let X := rowUpperLift ν ψ U
  let Xq := rowUpperLift ν ψ Uq
  let Y := rowUpperLift ν ψ D
  let Yq := rowUpperLift ν ψ Dq
  let I := rowUpperLift ν ψ S⁻¹
  let F := rowUpperLift ν ψ E
  let J := rowSwapPerm (n := m + 1) ν ψ i
  let t := ψ (val0 ν q) ⊗ₜ[ℚ] ψ (val0 ν q)
  let T : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
    rowTensorTranslation t
  have hS : IsDiagUnit S.val := simpleRescaleUnit_isDiag (n := m + 1) i hq
  have hD : IsDiagUnit D.val :=
    simpleDiagonalUnit_isDiag (n := m + 1) i (one_ne_zero : (1 : K) ≠ 0)
  have hP : P * P = 1 := Units.ext (permBlock_adjSwap_mul_self (n := m + 1) i)
  have hS_inv : IsDiagUnit (S⁻¹).val := isDiagUnit_inv hS
  have hE : IsDiagUnit E.val := isDiagUnit_adjSwap_conj hS_inv i
  have hIP : P * S⁻¹ = E * P := by
    change _ = (P * S⁻¹ * P) * P
    rw [mul_assoc (P * S⁻¹) P P, hP, mul_one]
  have hJT : J * T = T * J := by
    have hc := (rowPermutationLift_commute_translation ν ψ (adjSwap (n := m + 1) i) t).eq
    rw [rowPermutationLift_adjSwap] at hc
    exact hc
  have hZT : Z * T = T * Z := (rowUpperLift_commute_translation ν ψ S t).eq
  have hYT : Y * T = T * Y := (rowUpperLift_commute_translation ν ψ D t).eq
  have hXqT : Xq * T = T * Xq := (rowUpperLift_commute_translation ν ψ Uq t).eq
  have hJI : J * I = F * J := rowSwapPerm_mul_diag (n := m + 1) ν ψ i hS_inv hIP
  have hInv : Z⁻¹ = T * I := by
    change (rowUpperLift ν ψ S)⁻¹ = _
    rw [rowUpperLift_diag_inv ν ψ hS]
    have he : rowDiagTensor ν ψ S.val S.val = t :=
      rowDiagTensor_simpleRescale_self (n := m + 1) ν ψ i hq
    rw [he]
  have hZY : Z * Y = rowUpperLift ν ψ (S * D) := by
    change rowUpperLift ν ψ S * rowUpperLift ν ψ D = _
    have he : rowDiagTensor ν ψ S.val D.val = 0 :=
      rowDiagTensor_rescale_unit_diag_zero (n := m + 1) ν ψ i hq
    rw [rowUpperLift_mul ν ψ hS.inUpperBorel hD.inUpperBorel, he,
      rowTensorTranslation_zero, one_mul]
  have hZYF : (Z * Y) * F = Yq := by
    rw [hZY]
    change rowUpperLift ν ψ (S * D) * rowUpperLift ν ψ E = _
    have he : rowDiagTensor ν ψ (S * D).val E.val = 0 :=
      rowDiagTensor_rescale_swap_inv_zero (n := m + 1) ν ψ i hq
    rw [rowUpperLift_mul ν ψ (hS.inUpperBorel.mul hD.inUpperBorel) hE.inUpperBorel, he,
      rowTensorTranslation_zero, one_mul]
    exact congrArg (rowUpperLift ν ψ) (simpleRescaleUnit_diag_factor (n := m + 1) i hq)
  have hMid : Z * (Y * J) * Z⁻¹ = T * (Yq * J) := by
    calc
      _ = Z * (Y * (J * T)) * I := by rw [hInv]; simp only [mul_assoc]
      _ = ((Z * Y) * T) * (J * I) := by rw [hJT]; simp only [mul_assoc]
      _ = T * ((Z * Y) * (F * J)) := by
        rw [hJI, mul_assoc Z Y T, hYT, ← mul_assoc Z T Y, hZT]
        simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc (Z * Y) F J, hZYF]
  have hX : Z * X * Z⁻¹ = Xq := by
    change rowUpperLift ν ψ S * rowUpperLift ν ψ U * (rowUpperLift ν ψ S)⁻¹ = _
    rw [rowUpperLift_diag_conj_upperUni ν ψ hS (simpleUpperUnit_upperUni (n := m + 1) i 1)]
    exact congrArg (rowUpperLift ν ψ) (simpleRescaleUnit_upper_conj (n := m + 1) i hq)
  have hY : rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i q) =
      Z * (X * Y * J * X) * Z⁻¹ := by
    rw [← simpleRescaleUnit_lower_conj (n := m + 1) i hq]
    change rowTriangularLift ν ψ Fin.revPerm (S * simpleLowerUnit (n := m + 1) i (1 : K) * S⁻¹) = _
    rw [rowTriangularLift_diag_conj_upperUni ν ψ Fin.revPerm hS
      (simpleLowerUnit_rev_order_upperUni i 1)]
    change Z * rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i (1 : K)) * Z⁻¹ = _
    rw [rowLowerLift_simple_one_factor]
  change rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i q) = T * (Xq * Yq * J * Xq)
  rw [hY]
  calc
    _ = (Z * X * Z⁻¹) * (Z * (Y * J) * Z⁻¹) * (Z * X * Z⁻¹) := by simp [mul_assoc]
    _ = _ := by rw [hX, hMid, ← mul_assoc Xq T, hXqT]; simp only [mul_assoc]

end Counting
