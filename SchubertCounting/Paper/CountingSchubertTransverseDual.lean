module

public import SchubertCounting.FlagVarieties.Charts.BigCellPoints
public import SchubertCounting.Paper.CountingTangentDual
public import Mathlib.Tactic.NoncommRing

/-! # First-order matrices representing flag tangent vectors -/

@[expose] public section

namespace Counting

open FlagVarieties
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "D" => DualNumber K

/-- A scalar matrix and its first-order change, combined over the dual numbers. -/
def dualFrame (A B : Mat K) : Mat D := fun i j => ⟨A i j, B i j⟩

/-- Matrix multiplication over the dual numbers differentiates by the product rule. -/
theorem dualFrame_mul (A B C E : Mat K) :
    dualFrame A B * dualFrame C E = dualFrame (A * C) (A * E + B * C) := by
  ext i j : 1
  apply TrivSqZeroExt.ext
  · exact congrFun (congrFun (fstBlk_mul (dualFrame A B) (dualFrame C E)) i) j
  · exact congrFun (congrFun (epsBlk_mul (dualFrame A B) (dualFrame C E)) i) j

/-- Invertibility of a first-order frame follows from invertibility at the base point. -/
theorem dualFrame_isUnit_det (A B : Mat K) (hA : IsUnit A.det) :
    IsUnit (dualFrame A B).det := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  have he := RingHom.map_det (TrivSqZeroExt.fstHom K K K).toRingHom (dualFrame A B)
  change (dualFrame A B).det.fst = A.det at he
  rw [he]
  exact hA

private theorem dualFrame_one : dualFrame (1 : Mat K) 0 = 1 := by
  ext i j : 1
  apply TrivSqZeroExt.ext <;> by_cases h : i = j <;> simp [dualFrame, Matrix.one_apply, h]

private theorem dualFrame_leftMotion_inv (G A : Mat K) (hG : IsUnit G.det) :
    (dualFrame G (A * G))⁻¹ = dualFrame G⁻¹ (-(G⁻¹ * A)) := by
  have hprod : dualFrame G (A * G) * dualFrame G⁻¹ (-(G⁻¹ * A)) = 1 := by
    rw [dualFrame_mul, Matrix.mul_nonsing_inv G hG, mul_neg,
      Matrix.mul_nonsing_inv_cancel_left G A hG,
      Matrix.mul_nonsing_inv_cancel_right G A hG, neg_add_cancel, dualFrame_one]
  exact ((Matrix.nonsing_inv_mul_cancel_left (dualFrame G (A * G))
    (dualFrame G⁻¹ (-(G⁻¹ * A))) (dualFrame_isUnit_det G (A * G) hG)).symm.trans
    (by rw [hprod, Matrix.mul_one])).symm

private theorem dualFrame_leftMotion_relative (G A B : Mat K) (hG : IsUnit G.det) :
    (dualFrame G (A * G))⁻¹ * dualFrame G (B * G) =
      dualFrame 1 (G⁻¹ * (B - A) * G) := by
  rw [dualFrame_leftMotion_inv G A hG, dualFrame_mul, Matrix.nonsing_inv_mul G hG]
  congr 1
  noncomm_ring

/-- A first-order matrix obtained from the identity is upper triangular precisely
when its infinitesimal part is upper triangular. -/
theorem dualFrame_upper_iff (A : Mat K) :
    (dualFrame 1 A).IsUpperTriangular ↔ A.IsUpperTriangular := by
  constructor
  · intro h i j hij
    exact congrArg TrivSqZeroExt.snd (h hij)
  · intro h i j hij
    apply TrivSqZeroExt.ext
    · change (1 : Mat K) i j = 0
      exact Matrix.one_apply_ne hij.ne'
    · exact h hij

/-- First-order motions induce the same flag tangent vector precisely when their
difference preserves the column flag. The right-hand side writes this stabilizer
condition in the adapted frame. -/
theorem dual_frame_flag_eq_iff (G A B : Mat K) (hG : IsUnit G.det) :
    matrixFlag (dualFrame G (A * G)) (dualFrame_isUnit_det G (A * G) hG) =
      matrixFlag (dualFrame G (B * G)) (dualFrame_isUnit_det G (B * G) hG) ↔
        (G⁻¹ * (B - A) * G).IsUpperTriangular := by
  rw [matrixFlag_eq_iff, dualFrame_leftMotion_relative G A B hG]
  exact dualFrame_upper_iff _

/-- A constant first-order matrix is scalar extension of the original matrix. -/
theorem dualFrame_const (A : Mat K) : dualFrame A 0 = A.map (algebraMap K D) := by
  ext i j : 1
  rfl

omit [Field K] in
/-- Constant and infinitesimal entries determine the matrix over the dual numbers. -/
theorem dualFrame_fstBlk_epsBlk (A : Mat D) : dualFrame (fstBlk A) (epsBlk A) = A := by
  ext i j : 1
  exact TrivSqZeroExt.ext rfl rfl

/-- Acting by the same infinitesimal matrix on two frames for one flag gives the
same first-order flag. -/
theorem dual_frame_flag_of_same_base (G H B : Mat K) (hG : IsUnit G.det) (hH : IsUnit H.det)
    (he : matrixFlag G hG = matrixFlag H hH) :
    matrixFlag (dualFrame G (B * G)) (dualFrame_isUnit_det G (B * G) hG) =
      matrixFlag (dualFrame H (B * H)) (dualFrame_isUnit_det H (B * H) hH) := by
  let R := G⁻¹ * H
  have hR : IsUnit R.det := by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det G hG).mul hH
  have hu : R.IsUpperTriangular := (matrixFlag_eq_iff G H hG hH).mp he
  have huε : (dualFrame R 0).IsUpperTriangular := by
    rw [dualFrame_const]
    exact blockTriangular_map hu (algebraMap K D)
  have e : dualFrame G (B * G) * dualFrame R 0 = dualFrame H (B * H) := by
    have hr : G * R = H := Matrix.mul_nonsing_inv_cancel_left G H hG
    rw [dualFrame_mul, mul_zero, zero_add, Matrix.mul_assoc, hr]
  exact (matrixFlag_mul_of_upper _ _ (dualFrame_isUnit_det G (B * G) hG)
    (e.symm ▸ dualFrame_isUnit_det H (B * H) hH)
    (dualFrame_isUnit_det R 0 hR) huε).symm.trans (matrixFlag_congr' e)

end Counting
