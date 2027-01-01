module

public import SchubertCounting.Paper.CountingSpanChartConj
public import SchubertCounting.Paper.CountingSpanDiagConjLift
public import SchubertCounting.Paper.CountingChartsInverseBlock

/-! # Upper factor operations for appending a chart letter -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]
variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V]

/-- A unitriangular left factor has zero diagonal product correction. -/
theorem rowUpperLift_mul_unitri_left (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {U B : (Matrix (Fin n) (Fin n) K)ˣ} (hU : IsUpperUni U.val) (hB : InUpperBorel B.val) :
    rowUpperLift ν ψ U * rowUpperLift ν ψ B = rowUpperLift ν ψ (U * B) := by
  have he : rowDiagTensor ν ψ U.val B.val = 0 := by simp [rowDiagTensor, hU.2]
  rw [rowUpperLift_mul ν ψ hU.inUpperBorel hB, he, rowTensorTranslation_zero, one_mul]

/-- Conjugation by a diagonal unit rescales each matrix entry on the left and the right. -/
theorem diagUnit_conj_apply {D U : (Matrix (Fin n) (Fin n) K)ˣ}
    (hD : IsDiagUnit D.val) (i j : Fin n) :
    (D * U * D⁻¹).val i j = D.val i i * U.val i j * (D.val j j)⁻¹ := by
  change (D.val * U.val * D.inv) i j = _
  rw [diagUnit_inv_eq_diagonal hD, Matrix.mul_diagonal]
  rw [show (D.val * U.val) i j = D.val i i * U.val i j by
    conv_lhs => rw [diagUnit_eq_diagonal hD, Matrix.diagonal_mul]]

/-- Conjugation by a diagonal unit preserves upper unitriangularity. -/
theorem isUpperUni_conj_diag {D U : (Matrix (Fin n) (Fin n) K)ˣ}
    (hD : IsDiagUnit D.val) (hU : IsUpperUni U.val) : IsUpperUni (D * U * D⁻¹).val := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [diagUnit_conj_apply hD, hU.1 i j hij, mul_zero, zero_mul]
  · rw [diagUnit_conj_apply hD, hU.2, mul_one, mul_inv_cancel₀ (hD.2 i).ne_zero]

/-- A product of two diagonal units remains diagonal. -/
theorem isDiagUnit_mul {D E : (Matrix (Fin n) (Fin n) K)ˣ}
    (hD : IsDiagUnit D.val) (hE : IsDiagUnit E.val) : IsDiagUnit (D * E).val := by
  have he : (D * E).val = diagonal (fun i => D.val i i * E.val i i) := by
    calc
      _ = D.val * E.val := rfl
      _ = diagonal (fun i => D.val i i) * diagonal (fun i => E.val i i) :=
        congrArg₂ (· * ·) (diagUnit_eq_diagonal hD) (diagUnit_eq_diagonal hE)
      _ = _ := Matrix.diagonal_mul_diagonal _ _
  rw [he]
  exact ⟨fun i j h => diagonal_apply_ne _ h, fun i => by
    rw [diagonal_apply_eq]; exact (hD.2 i).mul (hE.2 i)⟩

/-- Conjugating a diagonal unit by a permutation reorders its diagonal. -/
theorem isDiagUnit_perm_conj {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    {D : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hD : IsDiagUnit D.val) :
    IsDiagUnit (permMatrixUnit K (m + 1) τ * D * (permMatrixUnit K (m + 1) τ)⁻¹).val := by
  have he : permMatrixUnit K (m + 1) τ⁻¹ = (permMatrixUnit K (m + 1) τ)⁻¹ := map_inv _ _
  simpa only [rowOrderFactor, he, inv_inv] using isDiagUnit_rowOrderFactor τ⁻¹ hD

/-- A simple upper shear can be split from the left of an upper unitriangular matrix. -/
theorem upperUni_split_simple (i : Fin (n - 1)) {B : (Matrix (Fin n) (Fin n) K)ˣ}
    (hB : IsUpperUni B.val) :
    ∃ (a : K) (C : (Matrix (Fin n) (Fin n) K)ˣ),
      IsUpperUni C.val ∧ C.val (letterLeft i) (letterRight i) = 0 ∧
        B = simpleUpperUnit i a * C := by
  let l := letterLeft i
  let r := letterRight i
  let a := B.val l r
  let C := (simpleUpperUnit i (-a)) * B
  have hX : simpleUpperUnit i a * simpleUpperUnit i (-a) = 1 := Units.ext (by
    change shear l r a * shear l r (-a) = 1
    rw [shear_mul_shear (letterLeft_ne_letterRight i), add_neg_cancel, shear_zero])
  refine ⟨a, C, (simpleUpperUnit_upperUni i (-a)).mul hB, ?_, ?_⟩
  · change (shear l r (-a) * B.val) l r = 0
    rw [shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, single_mul_apply_same,
      hB.2, mul_one, add_neg_cancel]
  · rw [show simpleUpperUnit i a * C = (simpleUpperUnit i a * simpleUpperUnit i (-a)) * B by
      simp only [C, mul_assoc], hX, one_mul]

/-- A zero at the simple root lets an upper unitriangular factor cross the adjacent swap. -/
theorem isUpperUni_adj_conj (i : Fin (n - 1)) {B : (Matrix (Fin n) (Fin n) K)ˣ}
    (hB : IsUpperUni B.val) (hz : B.val (letterLeft i) (letterRight i) = 0) :
    IsUpperUni (permMatrixUnit K n (adjSwap i) * B * (permMatrixUnit K n (adjSwap i))⁻¹).val := by
  let P := permMatrixUnit K n (adjSwap i)
  have hI : P⁻¹ = P := inv_eq_of_mul_eq_one_right (Units.ext (permBlock_adjSwap_mul_self i))
  change IsUpperUni (P * B * P⁻¹).val
  rw [hI]
  change IsUpperUni (permBlock (adjSwap i) * B.val * permBlock (adjSwap i))
  exact ⟨(inUpperBorel_conj_adjSwap i hB.inUpperBorel hz).1, fun k => by
    rw [diag_adjSwap_conj, hB.2]⟩

/-- Diagonal conjugation moves a unitriangular lift to the left with no correction. -/
theorem rowUpperLift_diag_move_right (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {D U : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) (hU : IsUpperUni U.val) :
    rowUpperLift ν ψ D * rowUpperLift ν ψ U =
      rowUpperLift ν ψ (D * U * D⁻¹) * rowUpperLift ν ψ D := by
  rw [← rowUpperLift_diag_conj_upperUni ν ψ hD hU]
  simp [mul_assoc]

/-- Diagonal conjugation moves a unitriangular lift to the right with no correction. -/
theorem rowUpperLift_diag_move_left (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {D U : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) (hU : IsUpperUni U.val) :
    rowUpperLift ν ψ U * rowUpperLift ν ψ D =
      rowUpperLift ν ψ D * rowUpperLift ν ψ (D⁻¹ * U * D) := by
  have hU' : IsUpperUni (D⁻¹ * U * D).val := by
    have he := isUpperUni_conj_diag (D := D⁻¹) (isDiagUnit_inv hD) hU
    rw [show (D⁻¹)⁻¹ = D from inv_inv D] at he
    exact he
  have h := rowUpperLift_diag_move_right ν ψ hD hU'
  have he : D * (D⁻¹ * U * D) * D⁻¹ = U := by simp [mul_assoc]
  rw [he] at h
  exact h.symm

end Counting
