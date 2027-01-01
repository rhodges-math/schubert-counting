module

public import SchubertCounting.Paper.CountingSchubertTransverseDual
public import SchubertCounting.Paper.CountingSchubertTransversePair
public import SchubertCounting.Paper.CountingSchubertTransverseNormal
public import SchubertCounting.FlagVarieties.Charts.BigCellBaseChange

/-! # First-order motions of retained steps of a flag -/

@[expose] public section

namespace Counting

open FlagVarieties Schubert.Geometry FlagVarieties.Foundations.QuotientCharts
open scoped Matrix

universe u

variable {K R : Type u} [Field K] [CommRing R] {n : ℕ}
local notation "D" => DualNumber K
local notation "Mat" => Matrix (Fin n) (Fin n)

private theorem stdSpan_map_le_cut_iff (G : Mat R) (m : ℕ) :
    (stdSpan R n m).map (Matrix.toLin' G) ≤ stdSpan R n m ↔
      ∀ i j : Fin n, j.val < m → m ≤ i.val → G i j = 0 := by
  constructor
  · intro h i j hj hi
    have hmem := h (Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨j, hj, rfl⟩ : (Pi.basisFun R (Fin n)) j ∈ stdSpan R n m))
    have hz := (mem_stdSpan_iff.mp hmem) i hi
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Pi.basisFun_apply,
      Matrix.mulVec_single_one,
      Matrix.col_apply] using hz
  · intro h
    rw [stdSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    apply mem_stdSpan_iff.mpr
    intro i hi
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Pi.basisFun_apply,
      Matrix.mulVec_single_one,
      Matrix.col_apply] using h i j hj hi

private theorem matrixFlag_step_mul_eq_iff (G B : Mat R) (hG : IsUnit G.det)
    (hGB : IsUnit (G * B).det) (j : Fin (n + 1)) :
    ((matrixFlag (G * B) hGB).step j).toSubmodule = ((matrixFlag G hG).step j).toSubmodule ↔
      (stdSpan R n j.val).map (Matrix.toLin' B) = stdSpan R n j.val := by
  let e := G.toLinearEquiv' ((Matrix.isUnit_iff_isUnit_det G).mpr hG).invertible
  have hi : Function.Injective (Matrix.toLin' G) := e.injective
  rw [matrixFlag_step, matrixFlag_step, Matrix.toLin'_apply', Matrix.mulVecLin_mul,
    Submodule.map_comp]
  exact (Submodule.map_injective_of_injective hi).eq_iff

private theorem dual_identity_map_stdSpan_iff (A : Mat K) (j : ℕ) :
    (stdSpan D n j).map (Matrix.toLin' (dualFrame 1 A)) = stdSpan D n j ↔
      (stdSpan K n j).map (Matrix.toLin' A) ≤ stdSpan K n j := by
  constructor
  · intro h
    apply (stdSpan_map_le_cut_iff A j).mpr
    intro i k hk hi
    exact congrArg TrivSqZeroExt.snd
      ((stdSpan_map_le_cut_iff (dualFrame 1 A) j).mp h.le i k hk hi)
  · intro h
    have hA := (stdSpan_map_le_cut_iff A j).mp h
    have hl (B : Mat K) (hB : ∀ i k : Fin n, k.val < j → j ≤ i.val → B i k = 0) :
        (stdSpan D n j).map (Matrix.toLin' (dualFrame 1 B)) ≤ stdSpan D n j := by
      apply (stdSpan_map_le_cut_iff (dualFrame 1 B) j).mpr
      intro i k hk hi
      refine TrivSqZeroExt.ext ?_ (hB i k hk hi)
      exact Matrix.one_apply_ne (ne_of_gt (Fin.lt_def.mpr (lt_of_lt_of_le hk hi)))
    have hback := hl (-A) (fun i k hk hi => by simp only [Matrix.neg_apply, hA i k hk hi, neg_zero])
    have he : dualFrame (1 : Mat K) A * dualFrame 1 (-A) = 1 := by
      rw [dualFrame_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, neg_add_cancel,
        dualFrame_const, Matrix.map_one _ (map_zero (algebraMap K D)) (map_one (algebraMap K D))]
    apply le_antisymm (hl A hA)
    have hm := Submodule.map_mono (f := Matrix.toLin' (dualFrame 1 A)) hback
    rwa [← Submodule.map_comp, Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
      he,
      Matrix.mulVecLin_one, Submodule.map_id] at hm

private theorem matrixFlag_cut_motion_iff (G A : Mat K) (hG : IsUnit G.det) (j : Fin (n + 1)) :
    (((matrixFlag G hG).step j).toSubmodule).map (Matrix.toLin' A) ≤
      ((matrixFlag G hG).step j).toSubmodule ↔
      (stdSpan K n j.val).map (Matrix.toLin' (G⁻¹ * A * G)) ≤ stdSpan K n j.val := by
  let e := G.toLinearEquiv' ((Matrix.isUnit_iff_isUnit_det G).mpr hG).invertible
  have hi : Function.Injective (Matrix.toLin' G) := e.injective
  have he : A * G = G * (G⁻¹ * A * G) := by
    rw [← Matrix.mul_assoc G (G⁻¹ * A) G, Matrix.mul_nonsing_inv_cancel_left G A hG]
  rw [matrixFlag_step, ← Submodule.map_comp, Matrix.toLin'_apply', Matrix.toLin'_apply',
    ← Matrix.mulVecLin_mul, he, Matrix.mulVecLin_mul, Submodule.map_comp]
  exact Submodule.map_le_map_iff_of_injective hi _ _

/-- A retained step agrees under two first-order motions exactly when their
difference preserves the underlying step of the flag. -/
theorem dual_frame_step_eq_iff (G A B : Mat K) (hG : IsUnit G.det) (j : Fin (n + 1)) :
    ((matrixFlag (dualFrame G (A * G)) (dualFrame_isUnit_det G (A * G) hG)).step j).toSubmodule =
      ((matrixFlag (dualFrame G (B * G)) (dualFrame_isUnit_det G (B * G) hG)).step j).toSubmodule ↔
      (((matrixFlag G hG).step j).toSubmodule).map (Matrix.toLin' (B - A)) ≤
        ((matrixFlag G hG).step j).toSubmodule := by
  let X := G⁻¹ * (B - A) * G
  let M := dualFrame G (A * G)
  let M' := dualFrame G (B * G)
  have hM := dualFrame_isUnit_det G (A * G) hG
  have hM' := dualFrame_isUnit_det G (B * G) hG
  have he : M * dualFrame 1 X = M' := by
    change dualFrame G (A * G) * dualFrame 1 X = _
    rw [dualFrame_mul, Matrix.mul_one, Matrix.mul_one]
    have hx : G * X = (B - A) * G := by
      change G * (G⁻¹ * (B - A) * G) = _
      rw [← Matrix.mul_assoc G (G⁻¹ * (B - A)), Matrix.mul_nonsing_inv_cancel_left G _ hG]
    rw [hx, sub_mul, sub_add_cancel]
  have hE : matrixFlag (M * dualFrame 1 X) (he.symm ▸ hM') = matrixFlag M' hM' :=
    matrixFlag_congr' he
  change ((matrixFlag M hM).step j).toSubmodule = ((matrixFlag M' hM').step j).toSubmodule ↔ _
  rw [← hE, eq_comm, matrixFlag_step_mul_eq_iff, dual_identity_map_stdSpan_iff]
  exact (matrixFlag_cut_motion_iff G (B - A) hG j).symm

/-- The subspaces retained from a flag at a specified finite family of ranks. -/
def retainedFlagSubspaces {s : ℕ} (F : CompleteFlag K n) (d : Fin s → Fin (n + 1)) :
    Set (Submodule K (CoordinateSpace K n)) := Set.range fun i => F.step (d i)

/-- Dual-number flags with the same base frame agree at the retained ranks if and
only if the difference of their motions belongs to the partial flag stabilizer. -/
theorem dual_frame_retained_steps_eq_iff {s : ℕ} (G A B : Mat K) (hG : IsUnit G.det)
    (d : Fin s → Fin (n + 1)) :
    (∀ i, ((matrixFlag (dualFrame G (A * G)) (dualFrame_isUnit_det G (A * G) hG)).step
        (d i)).toSubmodule =
      ((matrixFlag (dualFrame G (B * G)) (dualFrame_isUnit_det G (B * G) hG)).step
        (d i)).toSubmodule) ↔
      Matrix.toLin' (B - A) ∈ chainStabilizer (retainedFlagSubspaces
        (conormalFrameFlag G ((Matrix.isUnit_iff_isUnit_det G).mpr hG)) d) := by
  rw [forall_congr' fun i => dual_frame_step_eq_iff G A B hG (d i)]
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact h i
  · intro h i
    exact h _ ⟨i, rfl⟩

/-- A common infinitesimal motion gives the same retained steps from any two
frames for the same partial flag. -/
theorem dual_frames_retained_steps_of_same_base {s : ℕ} (G H A : Mat K)
    (hG : IsUnit G.det) (hH : IsUnit H.det) (d : Fin s → Fin (n + 1))
    (h : ∀ i, ((matrixFlag G hG).step (d i)).toSubmodule =
      ((matrixFlag H hH).step (d i)).toSubmodule) :
    ∀ i, ((matrixFlag (dualFrame G (A * G)) (dualFrame_isUnit_det G (A * G) hG)).step
        (d i)).toSubmodule =
      ((matrixFlag (dualFrame H (A * H)) (dualFrame_isUnit_det H (A * H) hH)).step
        (d i)).toSubmodule := by
  intro i
  have hg : coordinateRingFlagBaseChange (B := D) (matrixFlag G hG) =
      matrixFlag (dualFrame G 0) (dualFrame_isUnit_det G 0 hG) :=
    (matrixFlag_map G hG (dualFrame_const G ▸ dualFrame_isUnit_det G 0 hG)).trans
      (matrixFlag_congr' (dualFrame_const G).symm)
  have hh : coordinateRingFlagBaseChange (B := D) (matrixFlag H hH) =
      matrixFlag (dualFrame H 0) (dualFrame_isUnit_det H 0 hH) :=
    (matrixFlag_map H hH (dualFrame_const H ▸ dualFrame_isUnit_det H 0 hH)).trans
      (matrixFlag_congr' (dualFrame_const H).symm)
  have hc : ((matrixFlag (dualFrame G 0) (dualFrame_isUnit_det G 0 hG)).step
      (d i)).toSubmodule =
      ((matrixFlag (dualFrame H 0) (dualFrame_isUnit_det H 0 hH)).step (d i)).toSubmodule := by
    have h' : (matrixFlag G hG).step (d i) = (matrixFlag H hH).step (d i) :=
      Module.Grassmannian.ext (h i)
    rw [← hg, ← hh, coordinateRingFlagBaseChange_step, coordinateRingFlagBaseChange_step, h']
  let E := dualFrame (1 : Mat K) A
  have he (Y : Mat K) : E * dualFrame Y 0 = dualFrame Y (A * Y) := by
    change dualFrame 1 A * dualFrame Y 0 = _
    rw [dualFrame_mul, Matrix.one_mul, Matrix.mul_zero, zero_add]
  have hGε := dualFrame_isUnit_det G (A * G) hG
  have hHε := dualFrame_isUnit_det H (A * H) hH
  have eG : matrixFlag (dualFrame G (A * G)) hGε =
      matrixFlag (E * dualFrame G 0) ((he G).symm ▸ hGε) := matrixFlag_congr' (he G).symm
  have eH : matrixFlag (dualFrame H (A * H)) hHε =
      matrixFlag (E * dualFrame H 0) ((he H).symm ▸ hHε) := matrixFlag_congr' (he H).symm
  have e := congrArg (fun U => U.map (Matrix.toLin' E)) hc
  rw [matrixFlag_step, matrixFlag_step, ← Submodule.map_comp, ← Submodule.map_comp] at e
  simp only [Matrix.toLin'_apply', ← Matrix.mulVecLin_mul] at e
  rw [eG, eH, matrixFlag_step, matrixFlag_step]
  exact e


end Counting
