module

public import Mathlib.RingTheory.Derivation.Basic
public import SchubertCounting.Paper.CountingConormalTrace
public import SchubertCounting.SchubertIntersections.CellDecomposition

/-! # Differentiating a pair of complete flags in Bruhat position -/

@[expose] public section

namespace Counting

open Schubert.Geometry FlagVarieties
open FlagVarieties.Foundations
open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) L
local notation "End" => Module.End L (CoordinateSpace L n)

/-- The coordinate flag of an invertible frame over a field. -/
noncomputable def conormalFrameFlag (A : Mat) (hA : IsUnit A) : CompleteFlag L n :=
  RingFlag.toFieldFlag
    (FlagVarieties.matrixFlag A ((Matrix.isUnit_iff_isUnit_det A).mp hA))

private theorem conormalFrameFlag_step (A : Mat) (hA : IsUnit A) (j : Fin (n + 1)) :
    (conormalFrameFlag A hA).step j = (stdSpan L n j.val).map (Matrix.toLin' A) := by
  rw [conormalFrameFlag, RingFlag.toFieldFlag_step, FlagVarieties.matrixFlag_step]

/-- Every complete flag admits an invertible frame of its steps. -/
theorem exists_conormalFrameFlag (F : CompleteFlag L n) :
    ∃ (A : Mat) (hA : IsUnit A), conormalFrameFlag A hA = F := by
  obtain ⟨A, hA, hF⟩ := SchubertIntersections.exists_matrixFlag_eq (RingFlag.ofFieldFlag F)
  exact ⟨A, (Matrix.isUnit_iff_isUnit_det A).mpr hA, by
    rw [conormalFrameFlag, hF, RingFlag.toFieldFlag_ofFieldFlag]⟩

private theorem frameFlag_mul_upper (A B : Mat) (hA : IsUnit A) (hB : IsUnit B)
    (hupper : B.IsUpperTriangular) :
    conormalFrameFlag (A * B) (hA.mul hB) = conormalFrameFlag A hA :=
  congrArg RingFlag.toFieldFlag (FlagVarieties.matrixFlag_mul_of_upper A B
    ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    ((Matrix.isUnit_iff_isUnit_det (A * B)).mp (hA.mul hB))
    ((Matrix.isUnit_iff_isUnit_det B).mp hB) hupper)

private theorem frameFlag_eq_iff (A B : Mat) (hA : IsUnit A) (hB : IsUnit B) :
    conormalFrameFlag A hA = conormalFrameFlag B hB ↔
      (A⁻¹ * B).IsUpperTriangular := by
  change conormalFrameFlag A hA = conormalFrameFlag B hB ↔
    (A⁻¹ * B).BlockTriangular id
  rw [conormalFrameFlag, conormalFrameFlag, ← FlagVarieties.matrixFlag_eq_iff A B
    ((Matrix.isUnit_iff_isUnit_det A).mp hA) ((Matrix.isUnit_iff_isUnit_det B).mp hB)]
  constructor
  · intro h
    simpa only [RingFlag.ofFieldFlag_toFieldFlag] using congrArg RingFlag.ofFieldFlag h
  · exact congrArg RingFlag.toFieldFlag

/-- Apply a field derivation to the entries of a matrix. -/
def entryDeriv (D : Derivation K L L) (A : Mat) : Mat := A.map D

/-- The infinitesimal left motion of an invertible frame. -/
noncomputable def matrixMotion (D : Derivation K L L) (A : Mat) : Mat :=
  entryDeriv D A * A⁻¹

private theorem entryDeriv_mul (D : Derivation K L L) (A B : Mat) :
    entryDeriv D (A * B) = entryDeriv D A * B + A * entryDeriv D B := by
  ext i j
  simp only [entryDeriv, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem matrixMotion_mul (D : Derivation K L L) (A B : Mat) (hB : IsUnit B.det) :
    matrixMotion D (A * B) = matrixMotion D A + A * (entryDeriv D B * B⁻¹) * A⁻¹ := by
  calc
    _ = entryDeriv D A * (B * B⁻¹) * A⁻¹ + A * (entryDeriv D B * B⁻¹) * A⁻¹ := by
      unfold matrixMotion
      rw [entryDeriv_mul, Matrix.mul_inv_rev, add_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one]; rfl

private theorem upper_map_stdSpan_le (B : Mat) (hB : B.IsUpperTriangular) (j : ℕ) :
    (stdSpan L n j).map (Matrix.toLin' B) ≤ stdSpan L n j := by
  rintro _ ⟨v, hv, rfl⟩
  apply mem_stdSpan_iff.mpr
  intro i hi
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : j ≤ k.val
  · rw [mem_stdSpan_iff.mp hv k hk, mul_zero]
  · have hki : k < i := (lt_of_not_ge hk).trans_le hi
    rw [hB hki, zero_mul]

private theorem conj_mem_flagStabilizer (A B : Mat) (hA : IsUnit A) (hB : B.IsUpperTriangular) :
    Matrix.toLin' (A * B * A⁻¹) ∈ flagStabilizer (conormalFrameFlag A hA) := by
  intro j
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [conormalFrameFlag_step, ← Submodule.map_comp]
  have hcomp : (Matrix.toLin' (A * B * A⁻¹)).comp (Matrix.toLin' A) =
      (Matrix.toLin' A).comp (Matrix.toLin' B) := by
    simp only [Matrix.toLin'_apply', ← Matrix.mulVecLin_mul]
    rw [Matrix.nonsing_inv_mul_cancel_right A _ hdet]
  rw [hcomp, Submodule.map_comp]
  exact Submodule.map_mono (upper_map_stdSpan_le B hB j.val)

/-- Infinitesimal motions of two frames representing the same flag differ by a motion
preserving that flag. -/
theorem matrix_motion_sub_stabilizer (D : Derivation K L L) (A B : Mat)
    (hA : IsUnit A) (hB : IsUnit B) (h : conormalFrameFlag A hA = conormalFrameFlag B hB) :
    Matrix.toLin' (matrixMotion D B) - Matrix.toLin' (matrixMotion D A) ∈
      flagStabilizer (conormalFrameFlag A hA) := by
  let U := A⁻¹ * B
  have hu : IsUnit U := (Matrix.isUnit_nonsing_inv_iff.mpr hA).mul hB
  have hupper : U.IsUpperTriangular := (frameFlag_eq_iff A B hA hB).mp h
  have hmul : A * U = B := Matrix.mul_nonsing_inv_cancel_left A B
    ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hDupper : (entryDeriv D U).IsUpperTriangular := by
    intro i j hij
    change D (U i j) = 0
    rw [hupper hij, map_zero]
  let : Invertible U := hu.invertible
  have huinv : U⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hupper
  have hdiff : matrixMotion D B - matrixMotion D A =
      A * (entryDeriv D U * U⁻¹) * A⁻¹ := by
    rw [← hmul, matrixMotion_mul D A U ((Matrix.isUnit_iff_isUnit_det U).mp hu)]
    abel
  rw [← map_sub (Matrix.toLin' : Mat ≃ₗ[L] End), hdiff]
  exact conj_mem_flagStabilizer A _ hA (hDupper.mul huinv)

private theorem matrixFlag_congr {A B : Mat} {hA : IsUnit A} {hB : IsUnit B} (h : A = B) :
    conormalFrameFlag A hA = conormalFrameFlag B hB := by
  subst B
  rfl

/-- A common infinitesimal motion represents the differentiated pair of flags. Bruhat
decomposition supplies frames related by a constant permutation matrix. -/
theorem exists_shared_matrix_motion (D : Derivation K L L) (G H : Mat)
    (hG : IsUnit G) (hH : IsUnit H) :
    ∃ A : End, A - Matrix.toLin' (matrixMotion D G) ∈ flagStabilizer (conormalFrameFlag G hG) ∧
      A - Matrix.toLin' (matrixMotion D H) ∈ flagStabilizer (conormalFrameFlag H hH) := by
  have hrelative : IsUnit (G⁻¹ * H) := (Matrix.isUnit_nonsing_inv_iff.mpr hG).mul hH
  obtain ⟨B, C, w, hB, hC, huB, huC, hfactor⟩ :=
    TypeA.exists_upper_perm_upper_of_det_ne_zero n (G⁻¹ * H)
      ((Matrix.isUnit_iff_isUnit_det _).mp hrelative).ne_zero
  let P : Mat := pivotMatrix (K := L) w
  let Q := G * B
  let R := Q * P
  have hPdet : IsUnit P.det := by
    change IsUnit (pivotMatrix (K := L) w).det
    rw [SchubertIntersections.pivotMatrix_eq_permMatrix, Matrix.det_permutation]
    exact (Equiv.Perm.sign w.symm).isUnit.map (Int.castRingHom L)
  have hQ : IsUnit Q := hG.mul huB
  have hR : IsUnit R := hQ.mul ((Matrix.isUnit_iff_isUnit_det P).mpr hPdet)
  have hQflag : conormalFrameFlag Q hQ = conormalFrameFlag G hG :=
    frameFlag_mul_upper G B hG huB hB
  have hHmul : H = R * C := by
    calc
      H = G * (G⁻¹ * H) :=
        (Matrix.mul_nonsing_inv_cancel_left G H ((Matrix.isUnit_iff_isUnit_det G).mp hG)).symm
      _ = R * C := by rw [hfactor]; simp only [R, Q, P, Matrix.mul_assoc]
  have hRflag : conormalFrameFlag H hH = conormalFrameFlag R hR :=
    (matrixFlag_congr (hB := hR.mul huC) hHmul).trans
      (frameFlag_mul_upper R C hR huC hC)
  have hPderiv : entryDeriv D P = 0 := by
    ext i j
    change D (if w j = i then 1 else 0) = 0
    split <;> simp
  have hmotion : matrixMotion D R = matrixMotion D Q := by
    simp only [R, matrixMotion_mul D Q P hPdet, hPderiv, zero_mul, mul_zero, add_zero]
  refine ⟨Matrix.toLin' (matrixMotion D Q), matrix_motion_sub_stabilizer D G Q hG hQ hQflag.symm,
      ?_⟩
  rw [← hmotion]
  exact matrix_motion_sub_stabilizer D H R hH hR hRflag

end Counting
