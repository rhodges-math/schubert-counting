module

public import SchubertCounting.Paper.CountingDeodharRichardsonCell
public import SchubertCounting.Paper.CountingIncidenceFiberScheme
public import SchubertCounting.SchubertIntersections.CellNormalForm

/-! # Ring-valued frames of the affine type-A Richardson stratum -/

@[expose] public section

namespace Counting

open FlagVarieties Matrix SchubertIntersections
open scoped Matrix

noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A]

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))
local notation "P" => (permBlock Rev : Mat A)

private theorem reversal_det_isUnit : IsUnit (P : Mat A).det :=
  Matrix.isUnit_det_of_left_inverse (B := P) permBlock_rev_mul_self

private theorem borel_det_isUnit {b : Mat A} (hb : InUpperBorel b) : IsUnit b.det := by
  rw [Matrix.det_of_isUpperTriangular (show b.IsUpperTriangular from hb.1)]
  exact IsUnit.prod_univ_iff.mpr hb.2

/-- Left multiplication by an invertible frame preserves and reflects equality of flags. -/
theorem matrixFlag_left_mul_eq_iff (T F G : Mat A) (hT : IsUnit T.det) (hF : IsUnit F.det)
    (hG : IsUnit G.det) (hTF : IsUnit (T * F).det) (hTG : IsUnit (T * G).det) :
    matrixFlag (T * F) hTF = matrixFlag (T * G) hTG ↔ matrixFlag F hF = matrixFlag G hG := by
  rw [matrixFlag_eq_iff, matrixFlag_eq_iff, Matrix.mul_inv_rev,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left T _ hT]

/-- Equal flags represented by invertible matrices differ by a right upper Borel factor. -/
theorem upperBorel_change_of_matrixFlag_eq {F G : Mat A} (hF : IsUnit F.det) (hG : IsUnit G.det)
    (h : matrixFlag F hF = matrixFlag G hG) : ∃ c : Mat A, InUpperBorel c ∧ G = F * c := by
  let c := F⁻¹ * G
  have hDet : IsUnit c.det := by
    change IsUnit (F⁻¹ * G).det
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hF).mul hG
  exact ⟨c, Incidence.upperBorel_of_triangular_isUnit_det ((matrixFlag_eq_iff F G hF hG).mp h) hDet,
    (Matrix.mul_nonsing_inv_cancel_left F G hF).symm⟩

/-- The normalized cell frame lies in its ordinary Borel orbit. -/
theorem cellMatrix_inUpperOrbit_ring (a : Equiv.Perm (Fin n)) (x : CellIndex a → A) :
    InUpperOrbit a (cellMatrix a x) := by
  refine ⟨cellUpper a x, 1, ⟨cellUpper_isUpperTriangular a x, fun i => ?_⟩, inUpperBorel_one, ?_⟩
  · rw [cellUpper_diag]
    exact isUnit_one
  · rw [Matrix.mul_one, cellMatrix_eq_upper_perm]
    rfl

/-- The affine cell's inversion coordinates represent every ring-valued frame
in the ordinary Borel orbit. -/
theorem exists_cellFlag_of_upperOrbit_ring (a : Equiv.Perm (Fin n)) (H : Mat A)
    (hH : IsUnit H.det) (h : InUpperOrbit a H) :
    ∃ x : CellIndex a → A, cellFlag a x = matrixFlag H hH := by
  obtain ⟨b, c, hb, hc, hEq⟩ := h
  have hB : IsUnit (b * (permBlock a : Mat A)).det :=
    isUnit_of_mul_isUnit_left (by rwa [← Matrix.det_mul, ← hEq])
  obtain ⟨x, hx, -⟩ :=
    exists_cellFlag_eq_matrixFlag_upper_perm a hb.1 (borel_det_isUnit hb) (hgb := hB)
  have hFirst : matrixFlag H hH = matrixFlag (b * permBlock a) hB :=
    (matrixFlag_congr' hEq (hg' := hEq ▸ hH)).trans
      (matrixFlag_mul_of_upper (b * permBlock a) c hB _ (borel_det_isUnit hc) hc.1)
  exact ⟨x, hx.trans hFirst.symm⟩

private theorem reversal_mul_cancel (w : Equiv.Perm (Fin n)) : Rev * (Rev * w) = w := by
  rw [← mul_assoc, show Rev * Rev = 1 from Equiv.ext fun i => Fin.rev_rev i, one_mul]

/-- The normalized opposite cell frame lies in the lower orbit of its permutation. -/
theorem richardsonCellSecond_inLowerOrbit (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) :
    InLowerOrbit z (richardsonCellSecond a z q) := by
  have h := inLowerOrbit_rev_mul (cellMatrix_inUpperOrbit_ring (Rev * z) (q ∘ Sum.inr))
  rwa [reversal_mul_cancel] at h

/-- Upper triangularity of the relative frame places its first flag in both cells. -/
theorem richardsonCellFirst_inRichardson (a z : Equiv.Perm (Fin n))
    (q : RichardsonCellIndex a z → A) (h : (richardsonCellRelative a z q).IsUpperTriangular) :
    InRichardson a z (richardsonCellFirst a z q) := by
  have hFlags := (richardsonCellRelative_iff_flags a z q).mp h
  obtain ⟨c, hc, he⟩ := upperBorel_change_of_matrixFlag_eq _ _ hFlags.symm
  refine ⟨cellMatrix_inUpperOrbit_ring a (q ∘ Sum.inl), ?_⟩
  obtain ⟨X, b, hX, hb, hbEq⟩ := richardsonCellSecond_inLowerOrbit a z q
  exact ⟨X, b * c, hX, hb.mul hc, by rw [he, hbEq, Matrix.mul_assoc]⟩

/-- Every ring-valued frame in the Richardson intersection supplies both
normalized affine cell coordinate lists, satisfying the relative frame equations. -/
theorem exists_richardsonCellPoint_of_frame (a z : Equiv.Perm (Fin n)) (H : Mat A)
    (hH : IsUnit H.det) (hR : InRichardson a z H) :
    ∃ q : RichardsonCellIndex a z → A, (richardsonCellRelative a z q).IsUpperTriangular ∧
      matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q) =
          matrixFlag H hH := by
  obtain ⟨x, hx⟩ := exists_cellFlag_of_upperOrbit_ring a H hH hR.1
  have hD : IsUnit (P * H).det := by
    rw [Matrix.det_mul]
    exact (reversal_det_isUnit (A := A) (n := n)).mul hH
  obtain ⟨y, hy⟩ := exists_cellFlag_of_upperOrbit_ring (Rev * z) (P * H) hD
    (inUpperOrbit_rev_mul hR.2)
  let q : RichardsonCellIndex a z → A := Sum.elim x y
  have h₁ : cellFlag a (q ∘ Sum.inl) = matrixFlag H hH := hx
  have h₂ : cellFlag (Rev * z) (q ∘ Sum.inr) = matrixFlag (P * H) hD := hy
  have hD' : IsUnit (P * (P * H)).det := by
    rw [Matrix.det_mul]
    exact (reversal_det_isUnit (A := A) (n := n)).mul hD
  have hRev : P * (P * H) = H := by
    rw [← Matrix.mul_assoc, permBlock_rev_mul_self, Matrix.one_mul]
  have hSecond : matrixFlag (richardsonCellSecond a z q) (richardsonCellSecond_det_isUnit a z q) =
      matrixFlag H hH :=
    ((matrixFlag_left_mul_eq_iff P _ (P * H) reversal_det_isUnit _ hD
      (richardsonCellSecond_det_isUnit a z q) hD').mpr h₂).trans (matrixFlag_congr' hRev)
  exact ⟨q, (richardsonCellRelative_iff_flags a z q).mpr (h₁.trans hSecond.symm), h₁⟩

/-- The common flag determines both affine cell coordinate lists of the
Richardson equalizer. -/
theorem richardsonCellPoint_firstFlag_injective (a z : Equiv.Perm (Fin n)) :
    Function.Injective (fun q : {q : RichardsonCellIndex a z → A //
      (richardsonCellRelative a z q).IsUpperTriangular} =>
      matrixFlag (richardsonCellFirst a z q.val) (richardsonCellFirst_det_isUnit a z q.val)) := by
  intro q q' he
  have hUpper : q.val ∘ Sum.inl = q'.val ∘ Sum.inl := cellFlag_injective a he
  have h₂ := ((richardsonCellRelative_iff_flags a z q.val).mp q.property).symm.trans
    (he.trans ((richardsonCellRelative_iff_flags a z q'.val).mp q'.property))
  have hOpp : q.val ∘ Sum.inr = q'.val ∘ Sum.inr := by
    apply cellFlag_injective (Rev * z)
    exact (matrixFlag_left_mul_eq_iff P _ _ reversal_det_isUnit _ _
      (richardsonCellSecond_det_isUnit a z q.val)
      (richardsonCellSecond_det_isUnit a z q'.val)).mp h₂
  apply Subtype.ext
  funext i
  cases i with
  | inl i => exact congrFun hUpper i
  | inr i => exact congrFun hOpp i

end

end Counting
