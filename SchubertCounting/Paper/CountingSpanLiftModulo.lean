module

public import SchubertCounting.Paper.CountingSpanChartAppendDiag

/-! # Comparing lifts modulo the tensor span of a subspace -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Two lifted actions agree up to a translation in the given tensor span. -/
def RowLiftEqModulo {G : Type*} [Group G] (S : Submodule ℚ V)
    (A B : Equiv.Perm (G × (V ⊗[ℚ] V))) : Prop :=
  ∃ t ∈ rowTensorSpan S, A = rowTensorTranslation t * B

namespace RowLiftEqModulo

variable {G : Type*} [Group G] {S : Submodule ℚ V}
variable {A B C D : Equiv.Perm (G × (V ⊗[ℚ] V))}

/-- Equal lifts agree modulo the tensor span. -/
theorem of_eq (h : A = B) : RowLiftEqModulo S A B := by
  exact ⟨0, (rowTensorSpan S).zero_mem, by rw [rowTensorTranslation_zero, one_mul, h]⟩

/-- Reversing a comparison negates its translation. -/
theorem symm (h : RowLiftEqModulo S A B) : RowLiftEqModulo S B A := by
  obtain ⟨t, ht, he⟩ := h
  refine ⟨-t, (rowTensorSpan S).neg_mem ht, ?_⟩
  rw [he, ← mul_assoc, rowTensorTranslation_add, neg_add_cancel, rowTensorTranslation_zero, one_mul]

/-- Two successive comparisons add their translations. -/
theorem trans (h : RowLiftEqModulo S A B) (h' : RowLiftEqModulo S B C) :
    RowLiftEqModulo S A C := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨u, hu, hf⟩ := h'
  refine ⟨t + u, (rowTensorSpan S).add_mem ht hu, ?_⟩
  rw [he, hf, ← mul_assoc, rowTensorTranslation_add]

/-- Comparing products is compatible with translation-commuting lifts. -/
theorem mul (h : RowLiftEqModulo S A B) (h' : RowLiftEqModulo S C D)
    (hb : ∀ t : V ⊗[ℚ] V, Commute B (rowTensorTranslation t)) :
    RowLiftEqModulo S (A * C) (B * D) := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨u, hu, hf⟩ := h'
  refine ⟨t + u, (rowTensorSpan S).add_mem ht hu, ?_⟩
  rw [he, hf, ← rowTensorTranslation_add]
  calc
    _ = rowTensorTranslation t * ((B * rowTensorTranslation u) * D) := by simp only [mul_assoc]
    _ = _ := by rw [(hb u).eq]; simp only [mul_assoc]

/-- Multiplying both lifts on the right preserves the comparison. -/
theorem mul_right (h : RowLiftEqModulo S A B) (C : Equiv.Perm (G × (V ⊗[ℚ] V))) :
    RowLiftEqModulo S (A * C) (B * C) := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, by rw [he, mul_assoc]⟩

/-- Multiplying both lifts on the left preserves the comparison if the lift commutes
with every translation. -/
theorem mul_left (h : RowLiftEqModulo S A B) {C : Equiv.Perm (G × (V ⊗[ℚ] V))}
    (hc : ∀ t : V ⊗[ℚ] V, Commute C (rowTensorTranslation t)) :
    RowLiftEqModulo S (C * A) (C * B) :=
  (RowLiftEqModulo.of_eq rfl).mul h hc

/-- Right cancellation preserves the comparison. -/
theorem cancel_right (h : RowLiftEqModulo S (A * C) (B * C)) : RowLiftEqModulo S A B := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, mul_right_cancel (by rw [he, mul_assoc])⟩

/-- Comparing a lift with its translation detects membership of that translation. -/
theorem translation_mem {t : V ⊗[ℚ] V}
    (h : RowLiftEqModulo S (rowTensorTranslation t * A) A) : t ∈ rowTensorSpan S := by
  obtain ⟨u, hu, he⟩ := h
  have he' := mul_right_cancel he
  have hv := congrArg (fun f : Equiv.Perm (G × (V ⊗[ℚ] V)) => (f (1, 0)).2) he'
  change 0 + t = 0 + u at hv
  rw [zero_add, zero_add] at hv
  exact hv.symm ▸ hu

end RowLiftEqModulo

variable {m : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- Taking diagonal values in a permuted order only reindexes them. -/
theorem rowOrderFactor_diagonal (σ : Equiv.Perm (Fin (m + 1)))
    (B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (i : Fin (m + 1)) :
    (rowOrderFactor σ B).val i i = B.val (σ i) (σ i) := by
  change (permBlock σ⁻¹ * B.val * permBlock σ :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K) i i = _
  rw [permBlock_mul_mul_permBlock_apply]
  rfl

/-- A matrix diagonal takes its values in a prescribed submodule. -/
def RowDiagValuesIn (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (S : Submodule ℚ V)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Prop :=
  ∀ i, ψ (val0 ν (B i i)) ∈ S

variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {S : Submodule ℚ V}
variable {A B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}

/-- Unit diagonal entries have zero value. -/
theorem rowDiagValuesIn_of_ones (h : ∀ i, A.val i i = 1) : RowDiagValuesIn ν ψ S A.val := by
  intro i
  rw [h, val0_one, map_zero]
  exact S.zero_mem

/-- The diagonal condition is invariant under a permutation order. -/
theorem rowDiagValuesIn_orderFactor_iff (σ : Equiv.Perm (Fin (m + 1))) :
    RowDiagValuesIn ν ψ S (rowOrderFactor σ A).val ↔ RowDiagValuesIn ν ψ S A.val := by
  constructor
  · intro h i
    have hi := h (σ.symm i)
    rw [rowOrderFactor_diagonal, Equiv.apply_symm_apply] at hi
    exact hi
  · intro h i
    rw [rowOrderFactor_diagonal]
    exact h (σ i)

/-- The diagonal of an upper product has values in the same submodule. -/
theorem rowDiagValuesIn_mul_upper (hA : InUpperBorel A.val) (hB : InUpperBorel B.val)
    (hAs : RowDiagValuesIn ν ψ S A.val) (hBs : RowDiagValuesIn ν ψ S B.val) :
    RowDiagValuesIn ν ψ S (A * B).val := by
  intro i
  rw [chart_diagonal_value_mul ν ψ hA hB]
  exact S.add_mem (hAs i) (hBs i)

/-- If the first factor and the product have their diagonal values in the submodule, then the
right factor does too. -/
theorem rowDiagValuesIn_right_of_mul_upper (hA : InUpperBorel A.val) (hB : InUpperBorel B.val)
    (hAs : RowDiagValuesIn ν ψ S A.val) (hABs : RowDiagValuesIn ν ψ S (A * B).val) :
    RowDiagValuesIn ν ψ S B.val := by
  intro i
  have h := S.sub_mem (hABs i) (hAs i)
  rw [chart_diagonal_value_mul ν ψ hA hB] at h
  simpa only [add_sub_cancel_left] using h

/-- A diagonal pairing of values from the submodule belongs to its tensor span. -/
theorem rowDiagTensor_mem (hA : RowDiagValuesIn ν ψ S A.val)
    (hB : RowDiagValuesIn ν ψ S B.val) : rowDiagTensor ν ψ A.val B.val ∈ rowTensorSpan S := by
  apply Submodule.sum_mem
  intro i _
  exact rowTensorSpan_tmul_mem (hA i) (hB i)

/-- Upper triangular composition agrees modulo the tensor span when both diagonals lie there. -/
theorem rowUpperLift_mul_mod (hA : InUpperBorel A.val) (hB : InUpperBorel B.val)
    (hAs : RowDiagValuesIn ν ψ S A.val) (hBs : RowDiagValuesIn ν ψ S B.val) :
    RowLiftEqModulo S (rowUpperLift ν ψ A * rowUpperLift ν ψ B)
      (rowUpperLift ν ψ (A * B)) :=
  ⟨_, rowDiagTensor_mem hAs hBs, rowUpperLift_mul ν ψ hA hB⟩

/-- Composition in a permuted triangular order has the same comparison. -/
theorem rowTriangularLift_mul_mod (σ : Equiv.Perm (Fin (m + 1)))
    (hA : InUpperBorel (rowOrderFactor σ A).val) (hB : InUpperBorel (rowOrderFactor σ B).val)
    (hAs : RowDiagValuesIn ν ψ S A.val) (hBs : RowDiagValuesIn ν ψ S B.val) :
    RowLiftEqModulo S (rowTriangularLift ν ψ σ A * rowTriangularLift ν ψ σ B)
      (rowTriangularLift ν ψ σ (A * B)) :=
  ⟨_, rowDiagTensor_mem ((rowDiagValuesIn_orderFactor_iff σ).mpr hAs)
    ((rowDiagValuesIn_orderFactor_iff σ).mpr hBs), rowTriangularLift_mul ν ψ σ A B hA hB⟩

end Counting
