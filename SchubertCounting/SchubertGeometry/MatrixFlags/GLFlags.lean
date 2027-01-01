module

public import SchubertCounting.SchubertGeometry.MatrixFlags.Stabilizer
public import SchubertCounting.SchubertGeometry.MatrixFlags.Representation
public import SchubertCounting.SchubertGeometry.FlagVariety.Points
public import SchubertCounting.ReductiveGroups.GLn.GroupData
public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnWeylPoints

/-!
# General-linear flag points and complete matrix flags

The Borel quotient is identified with complete flags by taking initial column spans.
The upper-triangular stabilizer proves well-definedness and injectivity; adapted bases prove
surjectivity. The construction applies to dimensions zero and one as well.
-/

@[expose] public section

namespace SchubertGeometry.MatrixFlags

noncomputable section

open ReductiveGroups.GLn

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)

/-- The complete column flag represented by a general-linear group point. -/
def pointFlag (g : (ReductiveGroups.GLn.groupData K n).points) : CompleteFlag K n :=
  matrixFlag (groupDataPointsEquiv K n g) (groupDataPointsEquiv K n g).isUnit

/-- The Borel point subgroup consists exactly of upper-triangular matrices. -/
theorem mem_borel_iff_upper (g : (ReductiveGroups.GLn.groupData K n).points) :
    g ∈ (ReductiveGroups.GLn.groupData K n).borelPoints ↔
      (groupDataPointsEquiv K n g : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
  groupDataPoints_borel K n g

/-- Two group points have the same column flag exactly when they have the same Borel coset. -/
theorem pointFlag_eq_iff (g h : (ReductiveGroups.GLn.groupData K n).points) :
    pointFlag K n g = pointFlag K n h ↔
      flagProjection (ReductiveGroups.GLn.groupData K n) g =
        flagProjection (ReductiveGroups.GLn.groupData K n) h := by
  rw [flagProjection_eq_iff, mem_borel_iff_upper, pointFlag, pointFlag,
    matrixFlag_eq_iff_upperTriangular]
  simp only [map_mul, map_inv, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv]

/-- Every complete flag has a general-linear group point representative. -/
theorem pointFlag_surjective : Function.Surjective (pointFlag K n) := by
  intro F
  obtain ⟨A, hA, hF⟩ := exists_matrixFlag_eq F
  refine ⟨(groupDataPointsEquiv K n).symm hA.unit, ?_⟩
  simpa only [pointFlag, MulEquiv.apply_symm_apply, hA.unit_spec] using hF

/-- The map from the Borel quotient to complete flags. -/
def flagPointMap : flagPoints (ReductiveGroups.GLn.groupData K n) → CompleteFlag K n :=
  Quotient.lift (pointFlag K n) (fun _ _ h => (pointFlag_eq_iff K n _ _).mpr (Quotient.sound h))

/-- The Borel quotient is the same complete-flag carrier used by matrix coordinates. -/
def glFlagEquiv : flagPoints (ReductiveGroups.GLn.groupData K n) ≃ CompleteFlag K n :=
  Equiv.ofBijective (flagPointMap K n) ⟨by
    intro F H h
    induction F using Quotient.inductionOn with
    | _ g =>
      induction H using Quotient.inductionOn with
      | _ k => exact (pointFlag_eq_iff K n g k).mp h,
    by
      intro F
      obtain ⟨g, hg⟩ := pointFlag_surjective K n F
      exact ⟨flagProjection (ReductiveGroups.GLn.groupData K n) g, hg⟩⟩

/-- Multiplication of group points transports the corresponding complete flags. -/
theorem pointFlag_mul (g h : (ReductiveGroups.GLn.groupData K n).points) :
    pointFlag K n (g * h) = CompleteFlag.transport (pointFlag K n h)
      (Matrix.GeneralLinearGroup.toLin (groupDataPointsEquiv K n g)).toLinearEquiv := by
  simpa only [pointFlag, map_mul, Matrix.GeneralLinearGroup.coe_mul] using
    matrixFlag_mul_units (groupDataPointsEquiv K n g) (groupDataPointsEquiv K n h)

end

end SchubertGeometry.MatrixFlags
