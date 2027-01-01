module

public import SchubertCounting.Paper.CountingSpanLiftTransitionOps
public import SchubertCounting.Paper.CountingSpanChartForms

/-! # The two lifted descriptions of each flag in the three-flag comparison -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- A chart flag with its lower representative and upper form. -/
structure ChartFlagLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ γ : Equiv.Perm (Fin (m + 1))) (p : List V) where
  /-- The lower unitriangular factor. -/
  lower : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The lower factor is unitriangular. -/
  lowerUni : IsLowerUni lower.val
  /-- The upper form also records the omission tensor of this flag. -/
  upper : ChartUpperForm ν ψ τ p (lower * permMatrixUnit K (m + 1) γ)
    (rowLowerLift ν ψ lower * rowPermutationLift ν ψ m γ)

namespace ChartFlagLift

variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {S : Submodule ℚ V}
variable {τ γ : Equiv.Perm (Fin (m + 1))} {p : List V}

/-- The chosen matrix representative of the flag. -/
def repr (F : ChartFlagLift ν ψ τ γ p) : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  F.lower * permMatrixUnit K (m + 1) γ

/-- The lift of the flag's lower representative. -/
noncomputable def lift (F : ChartFlagLift ν ψ τ γ p) :
    Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
  rowLowerLift ν ψ F.lower * rowPermutationLift ν ψ m γ

/-- The upper triangular left factor, before the upper pivot permutation. -/
def upperLeft (F : ChartFlagLift ν ψ τ γ p) : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  F.upper.left * F.upper.diag

/-- The upper triangular left factor is invertible with nonzero diagonal. -/
theorem upperLeftBorel (F : ChartFlagLift ν ψ τ γ p) : InUpperBorel F.upperLeft.val :=
  F.upper.leftUni.inUpperBorel.mul F.upper.diagUnit.inUpperBorel

/-- The upper description of the representative reads the factors in order. -/
theorem repr_upper (F : ChartFlagLift ν ψ τ γ p) :
    F.repr = F.upperLeft * permMatrixUnit K (m + 1) τ * F.upper.right :=
  F.upper.matrix_eq

/-- The diagonal values of the left upper triangular factor lie in the omission value space. -/
theorem upperLeft_values (F : ChartFlagLift ν ψ τ γ p) (hp : ∀ x ∈ p, x ∈ S) :
    RowDiagValuesIn ν ψ S F.upperLeft.val :=
  rowDiagValuesIn_mul_upper F.upper.leftUni.inUpperBorel F.upper.diagUnit.inUpperBorel
    (rowDiagValuesIn_of_ones F.upper.leftUni.2)
    (fun j => chartIntegralSpan_le_submodule hp (F.upper.diagValues j))

/-- Modulo the tensor span of the omission values, the lower and upper descriptions lift
to the same action. -/
theorem lift_mod_upper (F : ChartFlagLift ν ψ τ γ p) (hp : ∀ x ∈ p, x ∈ S) :
    RowLiftEqModulo S F.lift (rowUpperLift ν ψ F.upperLeft * rowPermutationLift ν ψ m τ *
      rowUpperLift ν ψ F.upper.right) := by
  refine ⟨F.upper.tensor, F.upper.tensorTri.mem hp, ?_⟩
  have h := F.upper.lift_eq
  unfold chartUpperLift at h
  rw [rowUpperLift_mul_unitri_left ν ψ F.upper.leftUni F.upper.diagUnit.inUpperBorel] at h
  exact h

/-- A flag lift commutes with all translations of its tensor coordinate. -/
theorem lift_commute_translation (F : ChartFlagLift ν ψ τ γ p) (t : V ⊗[ℚ] V) :
    Commute F.lift (rowTensorTranslation t) :=
  (rowTriangularLift_commute_translation Fin.revPerm F.lower t).mul_left
    (rowPermutationLift_commute_translation ν ψ γ t)

end ChartFlagLift

/-- A distinguished path gives a representative with both lifted descriptions. -/
theorem DeodharPath.exists_flagLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {τ γ : Equiv.Perm (Fin (m + 1))} (p : DeodharPath K τ γ) :
    ∃ F : ChartFlagLift ν ψ τ γ (chartOmissionValues ν ψ p.steps p.coeff),
      F.repr.val = p.repr := by
  let L := deodharLowerUnit (m := m) 1 (insertionWord τ) p.steps p.coeff
  have hL : IsLowerUni L.val := by
    change IsLowerUni (deodharLowerUnit (m := m) 1 (insertionWord τ) p.steps p.coeff).val
    rw [deodharLowerUnit_val]
    exact isLowerUni_deodharLower p.valid p.coeff
  have hB : deodharProdUnit (m := m) (insertionWord τ) p.steps p.coeff =
      L * permMatrixUnit K (m + 1) γ := Units.ext (by
    rw [deodharProdUnit_val, Units.val_mul]
    change p.repr = L.val * permBlock γ
    rw [show L.val = deodharLower (n := m + 1) 1 (insertionWord τ) p.steps p.coeff from
      deodharLowerUnit_val _ _ _ _]
    exact p.repr_lower)
  have h := p.upper_form ν ψ
  rw [hB] at h
  obtain ⟨H⟩ := h
  refine ⟨⟨L, hL, H⟩, ?_⟩
  change (L * permMatrixUnit K (m + 1) γ).val = _
  rw [← hB, deodharProdUnit_val]
  rfl

variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {S : Submodule ℚ V}

/-- Stripping and restoring the right unitriangular factors gives the lifted transition and its
diagonal values. -/
theorem chartTransition_rightFactors (σ γ : Equiv.Perm (Fin (m + 1)))
    {A X Y B N M : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hA : InUpperBorel (rowOrderFactor σ A).val)
    (hX : InUpperBorel (rowOrderFactor σ X).val)
    (hY : InUpperBorel (rowOrderFactor σ Y).val) (hB : InUpperBorel B.val)
    (hM : IsUpperUni M.val) (hN : IsUpperUni N.val)
    (hAs : RowDiagValuesIn ν ψ S A.val) (hXs : RowDiagValuesIn ν ψ S X.val)
    (hYs : RowDiagValuesIn ν ψ S Y.val)
    (he : A * X * permMatrixUnit K (m + 1) γ * N = Y * permMatrixUnit K (m + 1) γ * M * B) :
    RowDiagValuesIn ν ψ S B.val ∧ RowLiftEqModulo S
      (rowTriangularLift ν ψ σ A * rowTriangularLift ν ψ σ X * rowPermutationLift ν ψ m γ *
        rowUpperLift ν ψ N)
      (rowTriangularLift ν ψ σ Y * rowPermutationLift ν ψ m γ * rowUpperLift ν ψ M *
        rowUpperLift ν ψ B) := by
  let P := permMatrixUnit K (m + 1) γ
  let C := M * B * N⁻¹
  have hC : InUpperBorel C.val :=
    (hM.inUpperBorel.mul hB).mul (isUpperUni_unit_inv hN).inUpperBorel
  have hE : A * X * P = Y * P * C := by
    have hh : A * X * P * N = Y * P * M * B := he
    apply mul_right_cancel (b := N)
    rw [hh]
    simp [C, mul_assoc]
  have hCs := chartTransition_diagonal σ γ hA hX hY hAs hXs hYs hE
  have hBs := (rowDiagValuesIn_sandwich_upper_iff hM hN hB).mp hCs
  refine ⟨hBs, ?_⟩
  have h := (chartTransition_mod σ γ hA hX hY hC hAs hXs hYs hCs hE).mul_right (rowUpperLift ν ψ N)
  have hh := rowUpperLift_sandwich_mul (ν := ν) (ψ := ψ) hM hN hB
  have hr : (rowTriangularLift ν ψ σ Y * rowPermutationLift ν ψ m γ * rowUpperLift ν ψ C) *
      rowUpperLift ν ψ N =
        rowTriangularLift ν ψ σ Y * rowPermutationLift ν ψ m γ * rowUpperLift ν ψ M *
          rowUpperLift ν ψ B := by
    rw [mul_assoc, show rowUpperLift ν ψ C * rowUpperLift ν ψ N =
      rowUpperLift ν ψ M * rowUpperLift ν ψ B from hh, ← mul_assoc]
  exact h.trans (RowLiftEqModulo.of_eq hr)

end Counting
