module

public import SchubertCounting.Paper.CountingSpanChartTensor
public import SchubertCounting.Paper.CountingValuedRootLift

/-! # The diagonal cost of appending one omission -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

omit [Module ℚ V] in
/-- Diagonal values add under multiplication of upper triangular units. -/
theorem chart_diagonal_value_mul (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {D E : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (hD : InUpperBorel D.val) (hE : InUpperBorel E.val) (j : Fin (m + 1)) :
    ψ (val0 ν ((D * E).val j j)) = ψ (val0 ν (D.val j j)) + ψ (val0 ν (E.val j j)) := by
  rw [Units.val_mul, IsUpper.mul_apply_self hD.1 hE.1,
    val0_mul ν (hD.2 j).ne_zero (hE.2 j).ne_zero, map_add]

omit [Module ℚ V] in
/-- The conjugated rank-one diagonal carries just the two opposite values of the omission. -/
theorem chart_simple_diagonal_value (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ : Equiv.Perm (Fin (m + 1))) (i : Fin m) {q : K} (hq : q ≠ 0) (j : Fin (m + 1)) :
    let P := permMatrixUnit K (m + 1) τ
    let E := simpleDiagonalUnit (n := m + 1) i hq
    let v := ψ (val0 ν q)
    ψ (val0 ν ((P * E * P⁻¹).val j j)) =
      if τ.symm j = letterLeft (n := m + 1) i then -v else
        if τ.symm j = letterRight (n := m + 1) i then v else 0 := by
  let E := simpleDiagonalUnit (n := m + 1) i hq
  change ψ (val0 ν ((permBlock τ * E.val * permBlock τ⁻¹ :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K) j j)) = _
  rw [permBlock_mul_mul_permBlock_apply]
  change ψ (val0 ν (diagonal (simpleDiagonalEntries (n := m + 1) i q) (τ.symm j) (τ.symm j))) = _
  rw [diagonal_apply_eq]
  unfold simpleDiagonalEntries
  split_ifs <;> simp [val0_inv ν hq]

omit [Module ℚ V] in
/-- Each new diagonal value is in the integral span of the new omission alone. -/
theorem chart_simple_diagonal_value_mem (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ : Equiv.Perm (Fin (m + 1))) (i : Fin m) {q : K} (hq : q ≠ 0)
    (p : List V) (j : Fin (m + 1)) :
    let P := permMatrixUnit K (m + 1) τ
    let E := simpleDiagonalUnit (n := m + 1) i hq
    ψ (val0 ν ((P * E * P⁻¹).val j j)) ∈ chartIntegralSpan (p ++ [ψ (val0 ν q)]) := by
  dsimp only
  rw [chart_simple_diagonal_value ν ψ τ i hq j]
  split_ifs
  · exact (chartIntegralSpan _).neg_mem (mem_chartIntegralSpan_snoc p _)
  · exact mem_chartIntegralSpan_snoc p _
  · exact (chartIntegralSpan _).zero_mem

/-- Pairing an old diagonal with the new one contributes a previous integral combination
tensored with the new omission value. -/
theorem chart_simple_diagonal_pair (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (τ : Equiv.Perm (Fin (m + 1))) (i : Fin m) {q : K} (hq : q ≠ 0)
    (D : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (p : List V)
    (hD : ∀ j, ψ (val0 ν (D.val j j)) ∈ chartIntegralSpan p) :
    let P := permMatrixUnit K (m + 1) τ
    let E := simpleDiagonalUnit (n := m + 1) i hq
    ∃ u ∈ chartIntegralSpan p,
      rowDiagTensor ν ψ D.val (P * E * P⁻¹).val = u ⊗ₜ[ℚ] ψ (val0 ν q) := by
  let a (j : Fin (m + 1)) := ψ (val0 ν (D.val j j))
  let c (j : Fin (m + 1)) :=
    if τ.symm j = letterLeft (n := m + 1) i then -a j else
      if τ.symm j = letterRight (n := m + 1) i then a j else 0
  refine ⟨∑ j, c j, ?_, ?_⟩
  · apply (chartIntegralSpan p).sum_mem
    intro j _
    dsimp only [c]
    split_ifs
    · exact (chartIntegralSpan p).neg_mem (hD j)
    · exact hD j
    · exact (chartIntegralSpan p).zero_mem
  · unfold rowDiagTensor
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chart_simple_diagonal_value ν ψ τ i hq j]
    change a j ⊗ₜ[ℚ] _ = c j ⊗ₜ[ℚ] _
    dsimp only [c]
    split_ifs <;> simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul]

end Counting
