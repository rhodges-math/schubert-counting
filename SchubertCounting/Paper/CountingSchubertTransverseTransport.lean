module

public import SchubertCounting.Paper.CountingConormalMotion
public import SchubertCounting.Paper.CountingConormalCriterion

/-! # Equivariance of the Schubert conormal obstruction -/

@[expose] public section

namespace Counting

open Schubert.Geometry FlagVarieties FlagVarieties.Foundations
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V
local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- Left multiplication on frames induces transport of the corresponding flags. -/
theorem conormal_frame_mul_transport (A G : Mat) (hA : IsUnit A) (hG : IsUnit G) :
    conormalFrameFlag (A * G) (hA.mul hG) =
      FieldFlags.transport (conormalFrameFlag G hG) (A.toLinearEquiv' hA.invertible) := by
  apply CompleteFlag.ext
  intro j
  rw [FieldFlags.transport_step, conormalFrameFlag, conormalFrameFlag,
    RingFlag.toFieldFlag_step, RingFlag.toFieldFlag_step, FlagVarieties.matrixFlag_step,
    FlagVarieties.matrixFlag_step, Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply',
        Matrix.mulVecLin_mul,
    Submodule.map_comp, Matrix.toLin'_apply']

private theorem conjugate_lowersFlag (e : V ≃ₗ[K] V) (F : CompleteFlag K n) (C : End)
    (h : LowersFlag C F) : LowersFlag (e.conjAlgEquiv K C) (FieldFlags.transport F e) := by
  intro j
  rw [FieldFlags.transport_step, FieldFlags.transport_step, ← Submodule.map_comp]
  have he : ((e.conjAlgEquiv K C).comp e.toLinearMap) = e.toLinearMap.comp C := by
    ext x
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [he, Submodule.map_comp]
  exact Submodule.map_mono (h j)

/-- Simultaneous transport of the intersection and reference flags preserves
surjectivity of the Schubert normal map. -/
theorem schubert_normal_surj_of_transport {ι : Type*} [Fintype ι] (e : V ≃ₗ[K] V)
    (F : CompleteFlag K n) (E : ι → CompleteFlag K n)
    (h : Function.Surjective (schubertNormalMap (FieldFlags.transport F e)
      (fun a => FieldFlags.transport (E a) e))) :
    Function.Surjective (schubertNormalMap F E) := by
  by_contra hfail
  obtain ⟨C, ⟨a, ha⟩, hsum, hlower⟩ := (schubert_normal_obstruction F E).mp hfail
  refine ((schubert_normal_obstruction _ _).mpr ?_) h
  refine ⟨fun a => e.conjAlgEquiv K (C a), ⟨a, ?_⟩, ?_, fun a => ⟨?_, ?_⟩⟩
  · exact fun hz => ha ((e.conjAlgEquiv K).injective (hz.trans (map_zero _).symm))
  · rw [← map_sum, hsum, map_zero]
  · exact conjugate_lowersFlag e F (C a) (hlower a).1
  · exact conjugate_lowersFlag e (E a) (C a) (hlower a).2

end Counting
