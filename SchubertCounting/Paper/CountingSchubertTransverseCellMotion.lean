module

public import SchubertCounting.Paper.CountingSchubertTransverseDual
public import SchubertCounting.Paper.CountingSchubertTransverseCodim
public import SchubertCounting.FlagVarieties.Charts.BigCellBaseChange

/-! # First-order motions of Schubert cell points -/

@[expose] public section

namespace Counting

open FlagVarieties FlagVarieties.Foundations Schubert.Geometry SchubertIntersections
open FlagVarieties.Foundations.QuotientCharts
open scoped Matrix

universe u

variable {K : Type u} [Field K] {n : ℕ}
local notation "D" => DualNumber K
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The ground field is an algebra over the dual numbers through the first projection. -/
local instance cellMotionReductionAlgebra : Algebra D K :=
    (TrivSqZeroExt.fstHom K K K).toRingHom.toAlgebra

/-- Reducing a dual frame returns its constant flag. -/
theorem dual_frame_flag_specialize (G B : Mat K) (hG : IsUnit G.det) :
    coordinateRingFlagBaseChange (B := K)
      (matrixFlag (dualFrame G B) (dualFrame_isUnit_det G B hG)) = matrixFlag G hG := by
  have he : (dualFrame G B).map (algebraMap D K) = G := rfl
  exact (matrixFlag_map _ _ (he.symm ▸ hG)).trans (matrixFlag_congr' he)

private theorem constant_perm_dualFrame (w : Equiv.Perm (Fin n)) :
    dualFrame (permBlock w : Mat K) 0 = (permBlock w : Mat D) := by
  rw [dualFrame_const]
  exact permMatrix_map w (algebraMap K D)

private theorem dualCellFrame_eq (G : Mat K) (hG : IsUnit G.det) (w : Equiv.Perm (Fin n))
    (x : CellIndex w → D) :
    ∃ J B : Mat K, IsUnit J.det ∧
      (G⁻¹ * B * G).IsUpperTriangular ∧
        dualFrame G 0 * cellMatrix w x = dualFrame J (B * J) := by
  let Uε := cellUpper w x
  let U := fstBlk Uε
  let V := epsBlk Uε
  let P := (permBlock w : Mat K)
  let J := G * U * P
  let B := G * V * U⁻¹ * G⁻¹
  have hUD : U.det = 1 := by
    have hu : U.IsUpperTriangular := fun {_ _} hij =>
      congrArg TrivSqZeroExt.fst (cellUpper_isUpperTriangular w x hij)
    rw [Matrix.det_of_isUpperTriangular hu]
    exact Finset.prod_eq_one fun i _ => congrArg TrivSqZeroExt.fst (cellUpper_diag w x i)
  have hU : IsUnit U.det := hUD ▸ isUnit_one
  have hUu : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr hU
  let _ : Invertible U := hUu.invertible
  have hVu : V.IsUpperTriangular := fun {_ _} hij =>
    congrArg TrivSqZeroExt.snd (cellUpper_isUpperTriangular w x hij)
  have huu : (U⁻¹ : Mat K).IsUpperTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular fun {_ _} hij =>
      congrArg TrivSqZeroExt.fst (cellUpper_isUpperTriangular w x hij)
  have hP := (Matrix.isUnit_iff_isUnit_det (permBlock w : Mat K)).mp (conormal_permBlock_isUnit w)
  have hJ : IsUnit J.det := by
    dsimp only [J, P]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hG.mul hU).mul hP
  refine ⟨J, B, hJ, ?_, ?_⟩
  · have hb : G⁻¹ * B * G = V * U⁻¹ := by
      calc
        _ = (G⁻¹ * G) * (V * U⁻¹) * (G⁻¹ * G) := by dsimp only [B]; noncomm_ring
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, Matrix.mul_one]
    rw [hb]
    exact hVu.mul huu
  · have hBJ : B * J = G * V * P := by
      calc
        _ = G * V * (U⁻¹ * (G⁻¹ * G) * U) * P := by dsimp only [B, J]; noncomm_ring
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
    rw [cellMatrix_eq_upper_perm]
    change dualFrame G 0 * (Uε * permBlock w) = _
    rw [← dualFrame_fstBlk_epsBlk Uε, ← constant_perm_dualFrame (K := K) w,
      dualFrame_mul, dualFrame_mul]
    change dualFrame (G * (U * P)) (G * (U * 0 + V * P) + 0 * (U * P)) = _
    rw [mul_zero, zero_add, zero_mul, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc G V, hBJ]

/-- A first-order point of a translated Schubert cell is a motion in the
sum of the stabilizers of the intersecting and reference flags. -/
theorem schubert_dual_normal_of_cell (G H A : Mat K) (hG : IsUnit G.det) (hH : IsUnit H.det)
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → D)
    (hC : IsUnit (dualFrame G 0 * cellMatrix w x).det)
    (h : matrixFlag (dualFrame H (A * H)) (dualFrame_isUnit_det H (A * H) hH) =
      matrixFlag (dualFrame G 0 * cellMatrix w x) hC) :
    Matrix.toLin' A
      ∈ flagStabilizer (conormalFrameFlag H ((Matrix.isUnit_iff_isUnit_det _).mpr hH)) ⊔
      flagStabilizer (conormalFrameFlag G ((Matrix.isUnit_iff_isUnit_det _).mpr hG)) := by
  obtain ⟨J, B, hJ, hB, he⟩ := dualCellFrame_eq G hG w x
  have hdual : matrixFlag (dualFrame H (A * H)) (dualFrame_isUnit_det H (A * H) hH) =
      matrixFlag (dualFrame J (B * J)) (dualFrame_isUnit_det J (B * J) hJ) :=
    h.trans (matrixFlag_congr' he)
  have hconstant : matrixFlag H hH = matrixFlag J hJ := by
    have hh := congrArg (coordinateRingFlagBaseChange (B := K)) hdual
    exact (dual_frame_flag_specialize H (A * H) hH).symm.trans
      (hh.trans (dual_frame_flag_specialize J (B * J) hJ))
  have hA : Matrix.toLin' (A - B) ∈
      flagStabilizer (conormalFrameFlag H ((Matrix.isUnit_iff_isUnit_det _).mpr hH)) := by
    apply (conormal_frame_stabilizer_iff H (A - B) _).mpr
    exact (dual_frame_flag_eq_iff H B A hH).mp
      ((dual_frame_flag_of_same_base H J B hH hJ hconstant).trans hdual.symm)
  exact Submodule.mem_sup.mpr ⟨Matrix.toLin' (A - B), hA, Matrix.toLin' B,
    (conormal_frame_stabilizer_iff G B _).mpr hB, by rw [← map_add, sub_add_cancel]⟩

end Counting
