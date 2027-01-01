module

public import SchubertCounting.Paper.CountingConormalChartDimension
public import SchubertCounting.Paper.CountingConormalCriterion
public import SchubertCounting.FlagVarieties.Charts.Cover

/-! # Conormal tuples and their pivot charts -/

@[expose] public section

namespace Counting

open FlagVarieties FlagVarieties.Foundations Schubert Schubert.Geometry
open scoped Matrix

noncomputable section

universe u

variable {k ι : Type u} [Field k] [Fintype ι] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) k
local notation "End" => Module.End k (CoordinateSpace k n)
local notation "Idx" => ConormalChartIndex ι n

/-- The cotangent vectors lower their reference flags, balance, and satisfy the
simultaneous length-`n` product equations. -/
def ConormalTuple (E : ι → CompleteFlag k n) (C : ι → End) : Prop :=
  (∀ a, LowersFlag (C a) (E a)) ∧ (∑ a, C a) = 0 ∧
    ∀ word : List ι, word.length = n → (word.map C).prod = 0

omit [Fintype ι] in
private theorem exists_pivot_frame (E : CompleteFlag k n) :
    ∃ (w : Equiv.Perm (Fin n)) (U : Mat) (hU : IsLowerUnitriangular U),
      conormalFrameFlag ((w.symm.toPEquiv.toMatrix : Mat) * U)
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_perm_mul w hU)) = E := by
  obtain ⟨w, hw⟩ := exists_inBigCell (RingFlag.ofFieldFlag E)
  obtain ⟨U, hU, hEq⟩ := bigCellMatrix_eq_perm_mul hw
  refine ⟨w, U, hU, ?_⟩
  have he : matrixFlag ((w.symm.toPEquiv.toMatrix : Mat) * U)
      (isUnit_det_perm_mul w hU) = RingFlag.ofFieldFlag E :=
    (matrixFlag_congr' hEq.symm).trans (matrixFlag_bigCellMatrix hw)
  rw [conormalFrameFlag, he, RingFlag.toFieldFlag_ofFieldFlag]

omit [Fintype ι] in
/-- Every tuple of cotangent data is represented in a tuple of pivot charts. The
matrices are recovered in the fixed standard basis. -/
theorem exists_conormal_chart_coordinates (E : ι → CompleteFlag k n) (C : ι → End) :
    ∃ (w : ι → Equiv.Perm (Fin n)) (x : Idx → k),
      (∀ a, conormalFrameFlag (conormalChartFrame w x a)
        (conormalChartFrame_isUnit w x a) = E a) ∧
      (∀ a, Matrix.toLin' (conormalChartFrame w x a * (conormalChartCovector x a)ᵀ) = C a) := by
  choose w U hU hE using fun a => exists_pivot_frame (E a)
  let G (a : ι) := ((w a).symm.toPEquiv.toMatrix : Mat) * U a
  let ξ (a : ι) := ((G a)⁻¹ * LinearMap.toMatrix' (C a))ᵀ
  let x : Idx → k := Sum.elim (fun p => U p.1 p.2.val.1 p.2.val.2)
    (fun p => ξ p.1 p.2.1 p.2.2)
  have hUx (a) : conormalChartUnipotent x a = U a := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hu := (hU a).1 (OrderDual.toDual_lt_toDual.mpr hij)
      simp only [conormalChartUnipotent, Matrix.of_apply, not_lt_of_gt hij, hij.ne,
        dite_false, ite_false, hu]
    · simp only [conormalChartUnipotent, Matrix.of_apply, lt_irrefl, dite_false,
        ite_true, (hU a).2]
    · simp only [conormalChartUnipotent, Matrix.of_apply, hji, dite_eq_left, x, Sum.elim_inl]
  have hGx (a) : conormalChartFrame w x a = G a := by
    rw [conormalChartFrame, hUx]
  refine ⟨w, x, ?_, ?_⟩
  · intro a
    unfold conormalFrameFlag
    exact congrArg RingFlag.toFieldFlag (matrixFlag_congr' (hGx a)) |>.trans (hE a)
  · intro a
    rw [hGx]
    change Matrix.toLin' (G a * (((G a)⁻¹ * LinearMap.toMatrix' (C a))ᵀ)ᵀ) = C a
    rw [Matrix.transpose_transpose,
        Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_perm_mul _ (hU a))]
    exact (Matrix.toLin'_apply' _).trans (LinearMap.mulVecLin_toMatrix' _)

/-- Failure of transversality of Schubert cells at some common point is equivalent
to a nonzero tuple in the conormal locus over the fixed reference flags. -/
theorem schubert_failure_iff_conormal_tuple (E : ι → CompleteFlag k n) :
    (∃ F : CompleteFlag k n, ¬ Function.Surjective (schubertNormalMap F E)) ↔
      ∃ C : ι → End, (∃ a, C a ≠ 0) ∧ ConormalTuple E C := by
  rw [exists_schubert_failure_iff]
  simp only [ConormalTuple, and_left_comm]

end

end Counting
