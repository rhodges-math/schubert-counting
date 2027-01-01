module

public import SchubertCounting.Paper.CountingSpanChartUpperStep
public import SchubertCounting.Paper.CountingSpanChartOmission
public import SchubertCounting.Paper.CountingSpanChartWord
public import SchubertCounting.Paper.CountingChartsInverseRead

/-! # The upper form with an integral triangular tensor -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The successive finite values at the omissions of a chart. -/
noncomputable def chartOmissionValues (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (steps : List DeodharStep) (q : ℕ → K) : List V :=
  (omissionCoeffs steps q).map (fun x => ψ (val0 ν x))

/-- An upper chart form with its matrix product, lift and omission values. -/
structure ChartUpperForm (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ : Equiv.Perm (Fin (m + 1))) (p : List V)
    (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ)
    (T : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V))) where
  /-- Left upper unitriangular factor. -/
  left : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- Diagonal factor to the left of the permutation. -/
  diag : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- Right upper unitriangular factor. -/
  right : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The translation between the original lift and the upper factors. -/
  tensor : V ⊗[ℚ] V
  /-- The left factor is upper unitriangular. -/
  leftUni : IsUpperUni left.val
  /-- The middle factor has only nonzero diagonal entries. -/
  diagUnit : IsDiagUnit diag.val
  /-- The right factor is upper unitriangular. -/
  rightUni : IsUpperUni right.val
  /-- Each diagonal value is an integral combination of the omission values. -/
  diagValues : ∀ j, ψ (val0 ν (diag.val j j)) ∈ chartIntegralSpan p
  /-- Each omission contributes a column with diagonal coefficient one. -/
  tensorTri : ChartTriangularTensor p tensor
  /-- The product of the matrix factors reconstructs the word. -/
  matrix_eq : B = chartUpperUnit τ left diag right
  /-- The product of the lifts of the matrix factors has the triangular correction. -/
  lift_eq : T = rowTensorTranslation tensor * chartUpperLift ν ψ τ left diag right

/-- The identity matrix is a diagonal unit. -/
theorem isDiagUnit_one : IsDiagUnit (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :=
  ⟨fun _ _ h => Matrix.one_apply_ne h, fun k => by rw [Matrix.one_apply_eq]; exact isUnit_one⟩

/-- A translation commutes with every lift in an upper form. -/
theorem chartUpperLift_commute_translation (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ : Equiv.Perm (Fin (m + 1))) (U D N : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ)
    (t : V ⊗[ℚ] V) :
    Commute (chartUpperLift ν ψ τ U D N) (rowTensorTranslation t) := by
  unfold chartUpperLift
  exact (((rowUpperLift_commute_translation ν ψ U t).mul_left
    (rowUpperLift_commute_translation ν ψ D t)).mul_left
      (rowPermutationLift_commute_translation ν ψ τ t)).mul_left
        (rowUpperLift_commute_translation ν ψ N t)

namespace ChartUpperForm

variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V}
variable {τ : Equiv.Perm (Fin (m + 1))} {p : List V}
variable {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
variable {T : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V))}

/-- The empty word has the identity upper form with zero translation. -/
def empty (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) :
    ChartUpperForm (m := m) ν ψ 1 [] 1 1 where
  left := 1
  diag := 1
  right := 1
  tensor := 0
  leftUni := isUpperUni_one
  diagUnit := isDiagUnit_one
  rightUni := isUpperUni_one
  diagValues j := by
    change ψ (val0 ν ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) j j)) ∈ _
    simpa only [Matrix.one_apply_eq, val0_one, map_zero] using
      (chartIntegralSpan ([] : List V)).zero_mem
  tensorTri := .nil
  matrix_eq := by simp [chartUpperUnit]
  lift_eq := by simp [chartUpperLift, rowUpperLift_one, rowTensorTranslation_zero]

/-- Appending an exchanged letter leaves the diagonal and tensor of the upper form unchanged. -/
private theorem appendUnitri (F : ChartUpperForm ν ψ τ p B T) (i : Fin m)
    (hτ : τ (letterLeft (n := m + 1) i) < τ (letterRight (n := m + 1) i))
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (hA : IsUpperUni A.val) :
    let s := adjSwap (n := m + 1) i
    Nonempty (ChartUpperForm ν ψ (τ * s) p (B * (A * permMatrixUnit K (m + 1) s))
      (T * (rowUpperLift ν ψ A * rowPermutationLift ν ψ m s))) := by
  intro s
  have h1 : IsDiagUnit (1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ).val := isDiagUnit_one
  have h1' : IsUpperUni (1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ).val := isUpperUni_one
  obtain ⟨U', N', hU', hN', hM, hL⟩ := chartUpperLift_append_simple ν ψ τ i hτ
    F.leftUni F.diagUnit F.rightUni hA h1 h1'
  have hM' : chartUpperUnit τ F.left F.diag F.right *
        (A * permMatrixUnit K (m + 1) s) =
      chartUpperUnit (τ * s) U' F.diag N' := by simpa [chartUpperUnit, s] using hM
  have hL' : chartUpperLift ν ψ τ F.left F.diag F.right *
        (rowUpperLift ν ψ A * rowPermutationLift ν ψ m s) =
      chartUpperLift ν ψ (τ * s) U' F.diag N' := by
    have h0 : rowDiagTensor ν ψ F.diag.val 1 = 0 := by simp [rowDiagTensor]
    simpa [chartUpperLift, rowUpperLift_one, h0, rowTensorTranslation_zero, s] using hL
  refine ⟨⟨U', F.diag, N', F.tensor, hU', F.diagUnit, hN', F.diagValues, F.tensorTri, ?_, ?_⟩⟩
  · conv_lhs => rw [F.matrix_eq]
    exact hM'
  · conv_lhs => rw [F.lift_eq]
    rw [mul_assoc, hL']

/-- An omitted exchange appends its value and adds exactly one triangular tensor column. -/
private theorem appendStay (F : ChartUpperForm ν ψ τ p B T) (i : Fin m)
    (hτ : τ (letterLeft (n := m + 1) i) < τ (letterRight (n := m + 1) i))
    {q : K} (hq : q ≠ 0) :
    Nonempty (ChartUpperForm ν ψ (τ * adjSwap (n := m + 1) i) (p ++ [ψ (val0 ν q)])
      (B * deodharLetterUnit i .stay q) (T * rowDeodharLetter ν ψ i .stay q)) := by
  let s := adjSwap (n := m + 1) i
  let A := simpleUpperUnit (n := m + 1) i q⁻¹
  let E := simpleDiagonalUnit (n := m + 1) i hq
  let P := permMatrixUnit K (m + 1) τ
  let E' := P * E * P⁻¹
  let v := ψ (val0 ν q)
  have hA : IsUpperUni A.val := simpleUpperUnit_upperUni (n := m + 1) i q⁻¹
  have hE : IsDiagUnit E.val := simpleDiagonalUnit_isDiag (n := m + 1) i hq
  have hE' : IsDiagUnit E'.val := isDiagUnit_perm_conj τ hE
  obtain ⟨U', N', hU', hN', hM, hL⟩ := chartUpperLift_append_simple ν ψ τ i hτ
    F.leftUni F.diagUnit F.rightUni hA hE hA
  obtain ⟨u, hu, hpair⟩ := chart_simple_diagonal_pair ν ψ τ i hq F.diag p F.diagValues
  refine ⟨⟨U', F.diag * E', N', F.tensor + v ⊗ₜ[ℚ] v + u ⊗ₜ[ℚ] v, hU',
    isDiagUnit_mul F.diagUnit hE', hN', fun j => ?_, .snoc F.tensorTri hu, ?_, ?_⟩⟩
  · rw [chart_diagonal_value_mul ν ψ F.diagUnit.inUpperBorel hE'.inUpperBorel]
    exact (chartIntegralSpan _).add_mem (chartIntegralSpan_append_le p _ (F.diagValues j))
      (chart_simple_diagonal_value_mem ν ψ τ i hq p j)
  · have he : deodharLetterUnit i .stay q = chartUpperUnit s A E A :=
      simpleLowerUnit_factor (n := m + 1) i hq
    conv_lhs => rw [F.matrix_eq, he]
    exact hM
  · have he : rowDeodharLetter ν ψ i .stay q =
        rowTensorTranslation (v ⊗ₜ[ℚ] v) * chartUpperLift ν ψ s A E A := by
      simpa only [rowDeodharLetter, chartUpperLift, v, s, A, E, rowPermutationLift_adjSwap] using
        rowLowerLift_simple_factor ν ψ i hq
    let Z := chartUpperLift ν ψ τ F.left F.diag F.right
    let W := chartUpperLift ν ψ s A E A
    let Tv : Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
      rowTensorTranslation (v ⊗ₜ[ℚ] v)
    have hc : Z * Tv = Tv * Z :=
      (chartUpperLift_commute_translation ν ψ τ F.left F.diag F.right _).eq
    conv_lhs => rw [F.lift_eq, he]
    change (rowTensorTranslation F.tensor * Z) * (Tv * W) = _
    calc
      _ = rowTensorTranslation F.tensor * ((Z * Tv) * W) := by simp only [mul_assoc]
      _ = (rowTensorTranslation F.tensor * Tv) * (Z * W) := by
        rw [hc]
        simp only [mul_assoc]
      _ = _ := by
        change (rowTensorTranslation F.tensor * rowTensorTranslation (v ⊗ₜ[ℚ] v)) *
          (chartUpperLift ν ψ τ F.left F.diag F.right * chartUpperLift ν ψ s A E A) = _
        rw [rowTensorTranslation_add, hL, hpair, ← mul_assoc, rowTensorTranslation_add]

/-- Appending any valid nonzero-omission letter gives the extended upper form. -/
theorem appendLetter (F : ChartUpperForm ν ψ τ p B T) (i : Fin m)
    (hτ : τ (letterLeft (n := m + 1) i) < τ (letterRight (n := m + 1) i))
    (s : DeodharStep) (q : K) (hnz : s = .stay → q ≠ 0) :
    Nonempty (ChartUpperForm ν ψ (τ * adjSwap (n := m + 1) i)
      (p ++ chartOmissionValues ν ψ [s] (fun _ => q))
      (B * deodharLetterUnit i s q) (T * rowDeodharLetter ν ψ i s q)) := by
  cases s with
  | up =>
    have h1 : IsUpperUni (1 : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ).val := isUpperUni_one
    simpa [chartOmissionValues, omissionCoeffs, deodharLetterUnit, rowDeodharLetter,
      rowUpperLift_one]
      using F.appendUnitri i hτ 1 h1
  | stay =>
    simpa [chartOmissionValues, omissionCoeffs] using F.appendStay i hτ (hnz rfl)
  | down =>
    simpa [chartOmissionValues, omissionCoeffs, deodharLetterUnit, rowDeodharLetter] using
      F.appendUnitri i hτ (simpleUpperUnit (n := m + 1) i q)
        (simpleUpperUnit_upperUni (n := m + 1) i q)

end ChartUpperForm

end Counting
