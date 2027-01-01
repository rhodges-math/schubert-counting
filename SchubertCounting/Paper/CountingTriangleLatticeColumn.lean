module

public import Mathlib.Tactic.Group
public import SchubertCounting.Paper.CountingSpanLiftTransitionOps
public import SchubertCounting.Paper.CountingSpanChartConj
public import SchubertCounting.Paper.CountingChartsInverseStep

/-! # The upper factors in an adjacent column exchange -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {K : Type*} [DivisionRing K]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- The upper-root coefficient read by an adjacent column exchange. -/
def upperColumnRatio (B : U) (i : Fin m) : K :=
  B.val (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) *
    (B.val (letterRight (n := m + 1) i) (letterRight (n := m + 1) i))⁻¹

private theorem columnSwapUnit_inv (i : Fin m) :
    (permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i))⁻¹ =
    permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) := by
  rw [← map_inv]
  rfl

/-- Clearing the root entry and swapping the adjacent positions gives the upper tail
of a selected column exchange and swaps the corresponding diagonal entries. -/
theorem column_select_upper (i : Fin m) {B : U} (hB : InUpperBorel B.val) :
    let P := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)
    ∃ D : U, InUpperBorel D.val ∧
      B * P = simpleUpperUnit (n := m + 1) i (upperColumnRatio B i) * P * D ∧
      ∀ j, D.val j j = B.val (adjSwap (n := m + 1) i j) (adjSwap (n := m + 1) i j) := by
  intro P
  let r := upperColumnRatio B i
  let X : U := simpleUpperUnit (n := m + 1) i r
  let C := X⁻¹ * B
  have hX := isUpperUni_unit_inv (simpleUpperUnit_upperUni (n := m + 1) i r)
  have hC := hX.inUpperBorel.mul hB
  have hz : C.val (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) = 0 := by
    change (shear (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) (-r) * B.val)
      (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) = 0
    rw [shear_mul_entry, ite_eq_left rfl, neg_mul]
    unfold r upperColumnRatio
    rw [mul_assoc, inv_mul_cancel₀ (hB.2 _).ne_zero, mul_one, add_neg_cancel]
  have hc (j) : C.val j j = B.val j j := by
    rw [Units.val_mul, IsUpper.mul_apply_self hX.1 hB.1, hX.2, one_mul]
  have hP : P⁻¹ = P := columnSwapUnit_inv i
  let D := P⁻¹ * C * P
  refine ⟨D, ?_, ?_, fun j => ?_⟩
  · change InUpperBorel (P⁻¹ * C * P).val
    rw [hP]
    exact inUpperBorel_conj_adjSwap (n := m + 1) i hC hz
  · change B * P = X * P * (P⁻¹ * (X⁻¹ * B) * P)
    group
  · change (P⁻¹ * C * P).val j j = _
    rw [hP]
    change (permBlock (adjSwap (n := m + 1) i) * C.val * permBlock (adjSwap (n := m + 1) i) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) j j = _
    rw [permBlock_mul_mul_permBlock_apply]
    exact hc _

/-- A nonzero root coefficient allows an omission. Its upper tail swaps the two diagonal
entries and then rescales them by the reciprocal and the negative of the omission parameter. -/
theorem column_omit_upper (i : Fin m) {B : U} (hB : InUpperBorel B.val)
    (hr : upperColumnRatio B i ≠ 0) :
    let q := (upperColumnRatio B i)⁻¹
    ∃ D : U, InUpperBorel D.val ∧
      B * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i) = simpleLowerUnit (n := m + 1) i q * D ∧
      ∀ j, D.val j j =
        (if j = letterLeft (n := m + 1) i then q⁻¹ else if j =
          letterRight (n := m + 1) i then -q else 1) *
          B.val (adjSwap (n := m + 1) i j) (adjSwap (n := m + 1) i j) := by
  intro q
  let P := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)
  let X : U := simpleUpperUnit (n := m + 1) i (upperColumnRatio B i)
  have hq : q ≠ 0 := inv_ne_zero hr
  have heq : q⁻¹ = upperColumnRatio B i := inv_inv _
  let A : U := simpleDiagonalUnit (n := m + 1) i hq
  let C := P⁻¹ * A⁻¹ * P
  have hC : IsDiagUnit C.val :=
    isDiagUnit_rowOrderFactor (adjSwap (n := m + 1) i)
      (isDiagUnit_inv (simpleDiagonalUnit_isDiag (n := m + 1) i hq))
  obtain ⟨D, hD, hselect, hdiag⟩ := column_select_upper i hB
  let D' := X⁻¹ * C * D
  have hX : IsUpperUni (X⁻¹).val :=
    isUpperUni_unit_inv (simpleUpperUnit_upperUni (n := m + 1) i (upperColumnRatio B i))
  refine ⟨D', (hX.inUpperBorel.mul hC.inUpperBorel).mul hD, ?_, fun j => ?_⟩
  · change B * P = simpleLowerUnit (n := m + 1) i q * D'
    rw [hselect, simpleLowerUnit_factor (n := m + 1) i hq, heq]
    change X * P * D = (X * A * P * X) * (X⁻¹ * (P⁻¹ * A⁻¹ * P) * D)
    group
  · have hv : C.val j j =
        (if j = letterLeft (n := m + 1) i then q⁻¹ else if j =
          letterRight (n := m + 1) i then -q else 1) := by
      change (P⁻¹ * A⁻¹ * P).val j j = _
      rw [columnSwapUnit_inv]
      change (permBlock (adjSwap (n := m + 1) i) * (A⁻¹).val * permBlock (adjSwap (n := m + 1) i) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) K) j j = _
      rw [permBlock_mul_mul_permBlock_apply]
      change diagonal (fun j => (simpleDiagonalEntries (n := m + 1) i q j)⁻¹)
        (adjSwap (n := m + 1) i j) (adjSwap (n := m + 1) i j) = _
      rw [diagonal_apply_eq]
      by_cases hL : j = letterLeft (n := m + 1) i
      · subst j
        simp [adjSwap, simpleDiagonalEntries, (letterLeft_ne_letterRight (n := m + 1) i).symm]
      by_cases hR : j = letterRight (n := m + 1) i
      · subst j
        simp [adjSwap, simpleDiagonalEntries, (letterLeft_ne_letterRight (n := m + 1) i).symm]
      rw [adjSwap_apply_of_ne (n := m + 1) i hL hR]
      simp [simpleDiagonalEntries, hL, hR]
    change (X⁻¹ * C * D).val j j = _
    simp only [Units.val_mul]
    rw [IsUpper.mul_apply_self (hX.1.mul hC.inUpperBorel.1) hD.1,
      IsUpper.mul_apply_self hX.1 hC.inUpperBorel.1, hX.2, one_mul, hv, hdiag]

end Counting
