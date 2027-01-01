module

public import SchubertCounting.Paper.CountingSchubertTransverseAvoidBoundary
public import SchubertCounting.Paper.CountingSchubertTransverseCellMotion
public import SchubertCounting.FlagVarieties.Charts.BigCellBaseChange

/-! # The tangent space of a Schubert cell in flag coordinates -/

@[expose] public section

namespace Counting

open FlagVarieties FlagVarieties.Foundations Schubert.Geometry SchubertIntersections
open scoped Matrix

universe u

variable {K : Type u} [Field K] {n : ℕ}
local notation "D" => DualNumber K
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "unitOfDet" => fun M => Iff.mpr (Matrix.isUnit_iff_isUnit_det M)

private theorem dualFrame_upper (G H : Mat K) (hG : G.IsUpperTriangular)
    (hH : H.IsUpperTriangular) : (dualFrame G H).IsUpperTriangular := by
  intro i j hij
  exact TrivSqZeroExt.ext (hG hij) (hH hij)

private theorem dualCell_motion_product (G T V : Mat K) (hG : IsUnit G.det)
    (w : Equiv.Perm (Fin n)) :
    dualFrame G 0 * (dualFrame (G⁻¹ * T) (G⁻¹ * V * G * (G⁻¹ * T)) * permBlock w) =
      dualFrame (T * permBlock w) (V * (T * permBlock w)) := by
  have hP : (permBlock w : Mat D) = dualFrame (permBlock w : Mat K) 0 := by
    rw [dualFrame_const]
    exact (permMatrix_map w (algebraMap K D)).symm
  rw [hP, dualFrame_mul, dualFrame_mul, mul_zero, zero_add, zero_mul, add_zero]
  have ht : G * (G⁻¹ * T) = T := Matrix.mul_nonsing_inv_cancel_left G T hG
  have hv : G * ((G⁻¹ * V * G) * (G⁻¹ * T) * permBlock w) = V * (T * permBlock w) := by
    calc
      _ = (G * G⁻¹) * V * (G * (G⁻¹ * T)) * permBlock w := by noncomm_ring
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hG, Matrix.one_mul, ht, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G (G⁻¹ * T), ht, hv]

/-- A first-order motion of a flag stays in the translated Schubert cell precisely
when its matrix lies in the sum of the two flag stabilizers. -/
theorem schubert_dual_cell_lift_iff (G H A : Mat K) (hG : IsUnit G.det) (hH : IsUnit H.det)
    (w : Equiv.Perm (Fin n))
    (hr : SchubertRelativePosition w (conormalFrameFlag H (unitOfDet _ hH))
      (conormalFrameFlag G (unitOfDet _ hG))) :
    (∃ x : CellIndex w → D,
      matrixFlag (dualFrame H (A * H)) (dualFrame_isUnit_det H (A * H) hH) =
        matrixFlag (dualFrame G 0 * cellMatrix w x)
          (by
            rw [Matrix.det_mul]; exact (dualFrame_isUnit_det G 0
              hG).mul (cellMatrix_isUnit_det w x))) ↔
      Matrix.toLin' A ∈ flagStabilizer (conormalFrameFlag H (unitOfDet _ hH)) ⊔
        flagStabilizer (conormalFrameFlag G (unitOfDet _ hG)) := by
  constructor
  · rintro ⟨x, hx⟩
    exact schubert_dual_normal_of_cell G H A hG hH w x _ hx
  · intro h
    obtain ⟨X, hX, Y, hY, hxy⟩ := Submodule.mem_sup.mp h
    let V := LinearMap.toMatrix' Y
    have hV : Matrix.toLin' V = Y :=
      (Matrix.toLin'_apply' _).trans (LinearMap.mulVecLin_toMatrix' _)
    have hn : (G⁻¹ * V * G).IsUpperTriangular :=
      (conormal_frame_stabilizer_iff G V (unitOfDet _ hG)).mp (by simpa only [hV] using hY)
    have hdiff : Matrix.toLin' (A - V) = X := by
      rw [map_sub, hV, ← hxy, add_sub_cancel_right]
    have hkeep :=
      (dual_frame_flag_eq_iff H V A hH).mpr
        ((conormal_frame_stabilizer_iff H (A - V) _).mp (by simpa only [hdiff] using hX))
    obtain ⟨T, hT, he, hf⟩ := hr
    have hTd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
    have he' : matrixFlag G hG = matrixFlag T hTd := by
      have E := congrArg RingFlag.ofFieldFlag he.symm
      simpa only [conormalFrameFlag, RingFlag.ofFieldFlag_toFieldFlag] using E
    let U := G⁻¹ * T
    have hU : IsUnit U.det := by
      rw [show U = G⁻¹ * T from rfl, Matrix.det_mul]
      exact (Matrix.isUnit_nonsing_inv_det G hG).mul hTd
    have hu : U.IsUpperTriangular := (matrixFlag_eq_iff G T hG hTd).mp he'
    let W := dualFrame U (G⁻¹ * V * G * U)
    have hW : IsUnit W.det := dualFrame_isUnit_det _ _ hU
    have hw : W.IsUpperTriangular := dualFrame_upper _ _ hu (hn.mul hu)
    let P := (permBlock w : Mat D)
    have hP : IsUnit P.det := by
      change IsUnit ((w.symm.toPEquiv.toMatrix : Mat D).det)
      rw [Matrix.det_permutation]
      exact (Equiv.Perm.sign w.symm).isUnit.map (Int.castRingHom D)
    have hWP : IsUnit (W * P).det := by rw [Matrix.det_mul]; exact hW.mul hP
    obtain ⟨x, hx, -⟩ := exists_cellFlag_eq_matrixFlag_upper_perm w hw hW (hgb := hWP)
    let G' := dualFrame G 0
    have hG' := dualFrame_isUnit_det G 0 hG
    let e := G'.toLinearEquiv' (unitOfDet _ hG').invertible
    have h₁ := matrixFlag_transport (cellMatrix w x) G' (cellMatrix_isUnit_det _ _)
      (by rw [Matrix.det_mul]; exact hG'.mul (cellMatrix_isUnit_det w x)) e rfl
    have h₂ := matrixFlag_transport (W * P) G' hWP (by rw [Matrix.det_mul]; exact hG'.mul hWP) e rfl
    have hleft : matrixFlag (G' * cellMatrix w x)
        (by rw [Matrix.det_mul]; exact hG'.mul (cellMatrix_isUnit_det w x)) =
        matrixFlag (G' * (W * P)) (by rw [Matrix.det_mul]; exact hG'.mul hWP) :=
      h₁.symm.trans ((congrArg (fun F => F.transport e) hx).trans h₂)
    have hTP : IsUnit (T * permBlock w).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hT.mul (conormal_permBlock_isUnit w))
    have hf' : matrixFlag (T * permBlock w) hTP = matrixFlag H hH := by
      have F := congrArg RingFlag.ofFieldFlag hf
      simpa only [conormalFrameFlag, RingFlag.ofFieldFlag_toFieldFlag] using F
    have hright := dual_frame_flag_of_same_base (T * permBlock w) H V hTP hH hf'
    have hprod := dualCell_motion_product G T V hG w
    exact ⟨x, hkeep.symm.trans (hright.symm.trans
      ((matrixFlag_congr' hprod.symm).trans hleft.symm))⟩

end Counting
