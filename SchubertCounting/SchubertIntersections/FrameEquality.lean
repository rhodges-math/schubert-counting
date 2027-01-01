module

public import SchubertCounting.SchubertIntersections.FrameFlags
public import SchubertCounting.SchubertIntersections.DiagonalUnitary

/-!
# Equality of flags represented by unitary frames

Two unitary frames represent the same complete flag precisely when their ratio
is diagonal. The intervening diagonal unitary is unique.

## Main results

* `unitaryFlag_eq_iff` characterizes equality by a diagonal frame ratio.
-/

@[expose] public section

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry

/-- Two unitary frames give the same flag exactly when their ratio is diagonal. -/
theorem unitaryFlag_eq_iff {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryFlag U = unitaryFlag V ↔ U⁻¹ * V ∈ diagonalUnitarySubgroup (Fin n) ℂ := by
  let : Invertible (U : Matrix (Fin n) (Fin n) ℂ) :=
    (Unitary.isUnit_coe (U := U)).invertible
  let : Invertible (V : Matrix (Fin n) (Fin n) ℂ) :=
    (Unitary.isUnit_coe (U := V)).invertible
  have hnatural : unitaryFlag U = unitaryFlag V ↔
      ∀ m, (FlagVarieties.stdSpan ℂ n m).map
          (Matrix.toLin' (U : Matrix (Fin n) (Fin n) ℂ)) =
        (FlagVarieties.stdSpan ℂ n m).map
          (Matrix.toLin' (V : Matrix (Fin n) (Fin n) ℂ)) := by
    constructor
    · intro h m
      rw [← unitaryFlag_stepNat, ← unitaryFlag_stepNat, h]
    · intro h
      apply CompleteFlag.ext
      intro j
      have heq := h j.val
      rw [← unitaryFlag_stepNat, ← unitaryFlag_stepNat] at heq
      simpa only [CompleteFlag.stepNat_fin] using heq
  rw [hnatural, FlagVarieties.map_stdSpan_eq_map_iff,
    mem_diagonalUnitarySubgroup, unitary_isDiag_iff, Matrix.invOf_eq_nonsing_inv,
    Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem U.prop)]
  rfl

end SchubertIntersections
