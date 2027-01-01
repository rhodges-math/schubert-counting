module

public import SchubertCounting.Paper.CountingSpanFlagComparisons
public import SchubertCounting.Paper.CountingSpanMongeTarget
public import SchubertCounting.Paper.CountingSpanChartTensorMatrix

/-! # The three flag comparisons put the full-rank tensor in the common value space -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {S : Submodule ℚ V}

/-- The third comparison uses two lower chart representatives to recover the target diagonal
and to compare the target lift with the product of the transition lifts. -/
theorem chartFlag_third_comparison
    {a a' z : Equiv.Perm (Fin (m + 1))} {pF pG : List V}
    (F : ChartFlagLift ν ψ a z pF) (G : ChartFlagLift ν ψ a' z pG)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (A : MongeTargetLift ν ψ g)
    (hgl : ∀ i j, i < j → g i j = 0) (hgd : ∀ i, g i i ≠ 0)
    {B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hB : InUpperBorel B.val) (hBs : RowDiagValuesIn ν ψ S B.val)
    (he : A.target * G.repr = F.repr * B) :
    RowDiagValuesIn ν ψ S A.target.val ∧
      RowLiftEqModulo S (rowLowerLift ν ψ A.target * G.lift) (F.lift * rowUpperLift ν ψ B) := by
  let r : Equiv.Perm (Fin (m + 1)) := Fin.revPerm
  have hg : (rowOrderFactor r A.target).val =
      permBlock Fin.revPerm * g * permBlock Fin.revPerm := by
    change permBlock r⁻¹ * A.target.val * permBlock r = _
    rw [A.target_eq]
    rfl
  have hA : InUpperBorel (rowOrderFactor r A.target).val := by
    rw [hg]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm]
      exact hgl _ _ (Fin.rev_lt_rev.mpr hij)
    · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm]
      exact isUnit_iff_ne_zero.mpr (hgd i.rev)
  have hG := (rowOrderFactor_rev_upperUni G.lowerUni).inUpperBorel
  have hF := (rowOrderFactor_rev_upperUni F.lowerUni).inUpperBorel
  have hGs : RowDiagValuesIn ν ψ S G.lower.val := rowDiagValuesIn_of_ones G.lowerUni.2
  have hFs : RowDiagValuesIn ν ψ S F.lower.val := rowDiagValuesIn_of_ones F.lowerUni.2
  have hE : A.target * G.lower * permMatrixUnit K (m + 1) z =
      F.lower * permMatrixUnit K (m + 1) z * B := by
    simpa only [ChartFlagLift.repr, mul_assoc] using he
  have hAs : RowDiagValuesIn ν ψ S A.target.val :=
    chartTransition_left_diagonal r z hA hG hF hGs hFs hBs hE
  refine ⟨hAs, ?_⟩
  have h := chartTransition_mod r z hA hG hF hB hAs hGs hFs hBs hE
  simpa only [ChartFlagLift.lift, rowLowerLift, r, mul_assoc] using h

/-- Combining all three comparisons places the target's full-rank tensor in the space spanned
by the three omission lists and the opposite diagonal. -/
theorem chartFlag_tensor_mem
    {a a' z : Equiv.Perm (Fin (m + 1))} {pF pG pH : List V}
    (F : ChartFlagLift ν ψ a z pF) (G : ChartFlagLift ν ψ a' z pG)
    (H : ChartFlagLift ν ψ a (Fin.revPerm * a') pH)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (A : MongeTargetLift ν ψ g)
    (hgl : ∀ i j, i < j → g i j = 0) (hgd : ∀ i, g i i ≠ 0)
    {B₁ B₂ : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hB₁ : InUpperBorel B₁.val) (hB₂ : InUpperBorel B₂.val)
    (hF : ∀ x ∈ pF, x ∈ S) (hG : ∀ x ∈ pG, x ∈ S) (hH : ∀ x ∈ pH, x ∈ S)
    (hΛs : RowDiagValuesIn ν ψ S A.diagonal.val)
    (h₁ : A.left * H.repr = F.repr * B₁)
    (h₂ : permMatrixUnit K (m + 1) Fin.revPerm * A.diagonal * A.right * G.repr = H.repr * B₂)
    (h₃ : A.target * G.repr = F.repr * (B₁ * B₂)) :
    A.tensor + rowDiagTensor ν ψ g g ∈ rowTensorSpan S := by
  obtain ⟨hB₁s, hFirst⟩ := chartFlag_first_comparison F H A.leftUni hB₁ hF hH h₁
  obtain ⟨hB₂s, hSecond⟩ := chartFlag_second_comparison G H A.diagUnit A.rightUni hB₂ hΛs hG h₂
  have hB₁₂s := rowDiagValuesIn_mul_upper hB₁ hB₂ hB₁s hB₂s
  obtain ⟨hAs, hThird⟩ := chartFlag_third_comparison F G A hgl hgd (hB₁.mul hB₂) hB₁₂s h₃
  let L := rowUpperLift (n := m + 1) ν ψ
  let J := rowPermutationLift ν ψ m Fin.revPerm
  let C := L A.left * J * L A.diagonal * L A.right
  have hSecond' : RowLiftEqModulo S (C * G.lift) ((L A.left * H.lift) * L B₂) := by
    have h := hSecond.mul_left (fun t => rowUpperLift_commute_translation ν ψ A.left t)
    simpa only [C, L, J, mul_assoc] using h
  have hPair : RowLiftEqModulo S ((F.lift * L B₁) * L B₂) (F.lift * L (B₁ * B₂)) := by
    have h := (rowUpperLift_mul_mod hB₁ hB₂ hB₁s hB₂s).mul_left F.lift_commute_translation
    simpa only [L, mul_assoc] using h
  have hComp := (hSecond'.trans (hFirst.mul_right (L B₂))).trans hPair
  have hThird' : RowLiftEqModulo S (rowTensorTranslation A.tensor * (C * G.lift))
      (F.lift * L (B₁ * B₂)) := by
    rw [A.lift_eq] at hThird
    simpa only [C, L, J, mul_assoc] using hThird
  have hη := (hThird'.trans hComp.symm).translation_mem
  have hDiag : rowDiagTensor ν ψ g g ∈ rowTensorSpan S := by
    simpa only [A.target_eq] using rowDiagTensor_mem hAs hAs
  exact (rowTensorSpan S).add_mem hη hDiag

/-- The full-rank tensor spans all target values after contracting its second factor. -/
theorem MongeTargetLift.target_values_mem
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (A : MongeTargetLift ν ψ g)
    (h : A.tensor + rowDiagTensor ν ψ g g ∈ rowTensorSpan S) (e : LowerPos (m + 1)) :
    ψ (val0 ν (g e.row e.col)) ∈ S := by
  have hle : Submodule.span ℚ (Set.range A.basisValues.get) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact A.tensorTri.values_mem A.valuesIndependent h (List.get_mem _ _)
  rw [← A.values_span] at hle
  exact hle (Submodule.subset_span (Set.mem_range_self e))

end Counting
