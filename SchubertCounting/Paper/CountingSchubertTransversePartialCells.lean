module

public import SchubertCounting.Paper.CountingSchubertTransverseComplete
public import SchubertCounting.Paper.CountingSchubertTransversePartialDual

/-! # Geometric tangent transversality for partial Schubert cells -/

@[expose] public section

namespace Counting

open FlagVarieties FlagVarieties.Foundations Schubert.Geometry SchubertIntersections
open FlagVarieties.Foundations.QuotientCharts
open scoped Matrix

universe u

variable {K : Type u} [Field K] {n s : ℕ}
local notation "D" => DualNumber K
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "unitOfDet" => fun M => Iff.mpr (Matrix.isUnit_iff_isUnit_det M)

/-- The ground field is an algebra over the dual numbers through the first projection. -/
local instance partialCellReductionAlgebra : Algebra D K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom.toAlgebra

/-- A partial flag lies in a translated Schubert cell if its retained steps agree
with the retained steps of some flag in the translated complete Schubert cell. -/
def InTranslatedPartialSchubertCell {R : Type u} [CommRing R] (d : Fin s → Fin (n + 1))
    (G H : Mat R) (hG : IsUnit G.det) (hH : IsUnit H.det) (w : Equiv.Perm (Fin n)) : Prop :=
  ∃ x : CellIndex w → R,
    ∀ i, ((matrixFlag H hH).step (d i)).toSubmodule =
      ((matrixFlag (G * cellMatrix w x)
        (by rw [Matrix.det_mul]; exact hG.mul (cellMatrix_isUnit_det w x))).step (d i)).toSubmodule

private theorem specialize_retained_steps (d : Fin s → Fin (n + 1)) (G H A B : Mat K)
    (hG : IsUnit G.det) (hH : IsUnit H.det)
    (h : ∀ i, ((matrixFlag (dualFrame G (A * G)) (dualFrame_isUnit_det G (A * G) hG)).step
      (d i)).toSubmodule = ((matrixFlag (dualFrame H (B * H))
        (dualFrame_isUnit_det H (B * H) hH)).step (d i)).toSubmodule) :
    ∀ i, ((matrixFlag G hG).step (d i)).toSubmodule =
      ((matrixFlag H hH).step (d i)).toSubmodule := by
  intro i
  have h' : (matrixFlag (dualFrame G (A * G)) (dualFrame_isUnit_det G (A * G) hG)).step (d i) =
      (matrixFlag (dualFrame H (B * H)) (dualFrame_isUnit_det H (B * H) hH)).step (d i) :=
    Module.Grassmannian.ext (h i)
  rw [← dual_frame_flag_specialize G (A * G) hG, ← dual_frame_flag_specialize H (B * H) hH,
    coordinateRingFlagBaseChange_step, coordinateRingFlagBaseChange_step, h']

/-- A first-order motion stays in the translated partial cell precisely when it
lies in the sum of the partial flag stabilizer and the reference stabilizer. -/
theorem schubert_dual_partial_cell_lift_iff (d : Fin s → Fin (n + 1)) (G H A : Mat K)
    (hG : IsUnit G.det) (hH : IsUnit H.det) (w : Equiv.Perm (Fin n))
    (hr : InTranslatedPartialSchubertCell d G H hG hH w) :
    InTranslatedPartialSchubertCell d (dualFrame G 0) (dualFrame H (A * H))
      (dualFrame_isUnit_det G 0 hG) (dualFrame_isUnit_det H (A * H) hH) w ↔
      Matrix.toLin' A
        ∈ chainStabilizer (retainedFlagSubspaces (conormalFrameFlag H (unitOfDet _ hH)) d) ⊔
        flagStabilizer (conormalFrameFlag G (unitOfDet _ hG)) := by
  let F := conormalFrameFlag H (unitOfDet _ hH)
  let E := conormalFrameFlag G (unitOfDet _ hG)
  let S := chainStabilizer (retainedFlagSubspaces F d)
  let hG' := dualFrame_isUnit_det G 0 hG
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h
    let C := dualFrame G 0 * cellMatrix w x
    have hC : IsUnit C.det := by
      change IsUnit (dualFrame G 0 * cellMatrix w x).det
      rw [Matrix.det_mul]
      exact hG'.mul (cellMatrix_isUnit_det w x)
    obtain ⟨J, B, hJ, hBJ⟩ := exists_dual_frame (matrixFlag C hC)
    have hd (i) : ((matrixFlag (dualFrame H (A * H))
        (dualFrame_isUnit_det H (A * H) hH)).step (d i)).toSubmodule =
        ((matrixFlag (dualFrame J (B * J)) (dualFrame_isUnit_det J (B * J) hJ)).step
          (d i)).toSubmodule :=
      (hx i).trans (congrArg (fun F => (F.step (d i)).toSubmodule) hBJ.symm)
    have h₀ := specialize_retained_steps d H J A B hH hJ hd
    have hc := dual_frames_retained_steps_of_same_base H J B hH hJ d h₀
    have hab : Matrix.toLin' (A - B) ∈ S :=
      (dual_frame_retained_steps_eq_iff H B A hH d).mp (fun i => (hc i).trans (hd i).symm)
    have hB := schubert_dual_normal_of_cell G J B hG hJ w x hC hBJ
    have hle : flagStabilizer (conormalFrameFlag J (unitOfDet _ hJ)) ≤ S := by
      intro Y hY U hU
      obtain ⟨i, rfl⟩ := hU
      change (((matrixFlag H hH).step (d i)).toSubmodule).map Y ≤
        ((matrixFlag H hH).step (d i)).toSubmodule
      rw [h₀ i]
      exact hY (d i)
    have hB' : Matrix.toLin' B ∈ S ⊔ flagStabilizer E := (sup_le_sup_right hle _) hB
    change Matrix.toLin' A ∈ S ⊔ flagStabilizer E
    rw [← show Matrix.toLin' (A - B) + Matrix.toLin' B = Matrix.toLin' A by
      rw [← map_add, sub_add_cancel]]
    exact (S ⊔ flagStabilizer E).add_mem ((le_sup_left : S ≤ S ⊔ flagStabilizer E) hab) hB'
  · intro h
    obtain ⟨U, hU, V, hV, huv⟩ := Submodule.mem_sup.mp h
    let B := LinearMap.toMatrix' V
    have hB : Matrix.toLin' B = V :=
      (Matrix.toLin'_apply' _).trans (LinearMap.mulVecLin_toMatrix' _)
    have hab : Matrix.toLin' (A - B) ∈ S := by
      rw [map_sub, hB, ← huv, add_sub_cancel_right]; exact hU
    have hd := (dual_frame_retained_steps_eq_iff H B A hH d).mpr hab
    obtain ⟨x₀, hx₀⟩ := hr
    let J := G * cellMatrix w x₀
    have hJ : IsUnit J.det := by
      change IsUnit (G * cellMatrix w x₀).det
      rw [Matrix.det_mul]
      exact hG.mul (cellMatrix_isUnit_det _ _)
    have hc := dual_frames_retained_steps_of_same_base H J B hH hJ d hx₀
    have hrel := (schubert_relativePosition_iff_cell G J hG hJ w).mpr ⟨x₀, rfl⟩
    have hVs : Matrix.toLin' B ∈ flagStabilizer (conormalFrameFlag J (unitOfDet _ hJ)) ⊔
        flagStabilizer E := by
      rw [hB]
      exact (le_sup_right : flagStabilizer E ≤ flagStabilizer
        (conormalFrameFlag J (unitOfDet _ hJ)) ⊔ flagStabilizer E) hV
    obtain ⟨x, hx⟩ := (schubert_dual_cell_lift_iff G J B hG hJ w hrel).mpr hVs
    exact ⟨x, fun i => (hd i).symm.trans ((hc i).trans
      (congrArg (fun F => (F.step (d i)).toSubmodule) hx))⟩

variable {ι : Type*}

/-- Surjectivity of the partial normal map gives transversality of the
projected Schubert cells. -/
theorem partial_cells_transverse_of_normal (d : Fin s → Fin (n + 1))
    (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det) (H : Mat K) (hH : IsUnit H.det)
    (w : ι → Equiv.Perm (Fin n))
    (hmem : ∀ a, InTranslatedPartialSchubertCell d (G a) H (hG a) hH (w a))
    (htrans : Function.Surjective (partialSchubertNormalMap
      (retainedFlagSubspaces (conormalFrameFlag H (unitOfDet _ hH)) d)
      (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a)))))
    (m : ι → Mat K) :
    ∃ A : Mat K, ∀ a, InTranslatedPartialSchubertCell d (dualFrame (G a) 0)
      (dualFrame H ((A - m a) * H)) (dualFrame_isUnit_det _ _ (hG a))
      (dualFrame_isUnit_det _ _ hH) (w a) := by
  let P := retainedFlagSubspaces (conormalFrameFlag H (unitOfDet _ hH)) d
  let E (a : ι) := conormalFrameFlag (G a) (unitOfDet _ (hG a))
  let S (a : ι) := chainStabilizer P ⊔ flagStabilizer (E a)
  obtain ⟨B, hB⟩ := htrans (fun a => (S a).mkQ (Matrix.toLin' (m a)))
  let A := LinearMap.toMatrix' B
  refine ⟨A, fun a => ?_⟩
  have hs : Matrix.toLin' (A - m a) ∈ S a := by
    change Matrix.toLin' (LinearMap.toMatrix' B - m a) ∈ S a
    rw [map_sub, Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
    exact (Submodule.Quotient.eq (S a)).mp (congrFun hB a)
  exact (schubert_dual_partial_cell_lift_iff d (G a) H (A - m a) (hG a) hH (w a) (hmem a)).mpr hs

variable [Fintype ι] [IsAlgClosed K]

/-- On a nonempty open of complete reference flags, partial Schubert cells
meet transversely for every retained rank sequence. -/
theorem schubert_transversality_partial_cells :
    ∃ q : MvPolynomial (ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n))) K, q ≠ 0 ∧
      ∀ x : ι → CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) → K,
        MvPolynomial.aeval (fun a : ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) =>
          x a.1 a.2) q ≠ 0 →
        let G (a : ι) := cellMatrix Fin.revPerm (x a)
        let hG (a : ι) := cellMatrix_isUnit_det Fin.revPerm (x a)
        ∀ (d : Fin s → Fin (n + 1)) (w : ι → Equiv.Perm (Fin n)) (H : Mat K) (hH : IsUnit H.det),
          (∀ a, InTranslatedPartialSchubertCell d (G a) H (hG a) hH (w a)) →
          ∀ m : ι → Mat K, ∃ A : Mat K, ∀ a,
            InTranslatedPartialSchubertCell d (dualFrame (G a) 0) (dualFrame H ((A - m a) * H))
              (dualFrame_isUnit_det _ _ (hG a)) (dualFrame_isUnit_det _ _ hH) (w a) := by
  obtain ⟨q, hq, hopen⟩ := exists_partial_flag_normal_open (K := K) (n := n) (ι := ι)
  refine ⟨q, hq, fun x hx d w H hH hmem m => ?_⟩
  let F := conormalFrameFlag H (unitOfDet _ hH)
  have hP : IsChain (· ≤ ·) (retainedFlagSubspaces F d) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rcases le_total (d i) (d j) with hij | hji
    · exact Or.inl (F.step_mono hij)
    · exact Or.inr (F.step_mono hji)
  exact partial_cells_transverse_of_normal d _ _ H hH w hmem (hopen x hx _ hP) m

end Counting
