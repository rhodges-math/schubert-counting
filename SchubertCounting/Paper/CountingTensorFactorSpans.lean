module

public import SchubertCounting.Paper.CountingSpanTensorRank
public import SchubertCounting.Paper.CountingSpanDimension

/-! # Recovering the two factor spaces of a tensor of full length -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Contraction with the second factor, regarded as a map on the dual space. -/
def tensorContraction (T : V ⊗[ℚ] V) : (V →ₗ[ℚ] ℚ) →ₗ[ℚ] V where
  toFun f := contractRowTensor f T
  map_add' f g := by
    induction T using TensorProduct.inductionOn with
    | tmul u v => simp [add_smul]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  map_smul' c f := by
    induction T using TensorProduct.inductionOn with
    | tmul u v => simp [smul_smul]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- The rank of a two-factor tensor is the rank of its contraction map. -/
noncomputable def tensorRank (T : V ⊗[ℚ] V) : ℕ :=
  Module.finrank ℚ (LinearMap.range (tensorContraction T))

variable {ι : Type*} [Fintype ι]

private theorem tensorContraction_sum (p q : ι → V) (f : V →ₗ[ℚ] ℚ) :
    tensorContraction (∑ i, p i ⊗ₜ[ℚ] q i) f = ∑ i, f (q i) • p i := by
  change contractRowTensor f _ = _
  simp only [map_sum, contractRowTensor_tmul]

private theorem tensorContraction_range_le (p q : ι → V) :
    LinearMap.range (tensorContraction (∑ i, p i ⊗ₜ[ℚ] q i)) ≤
      Submodule.span ℚ (Set.range p) := by
  rintro _ ⟨f, rfl⟩
  rw [tensorContraction_sum p q]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private theorem tensorContraction_range_of_independent (p q : ι → V)
    (hq : LinearIndependent ℚ q) :
    LinearMap.range (tensorContraction (∑ i, p i ⊗ₜ[ℚ] q i)) =
      Submodule.span ℚ (Set.range p) := by
  classical
  apply le_antisymm (tensorContraction_range_le p q)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨f, hf⟩ := exists_rowTensorCoord hq j
  refine ⟨f, ?_⟩
  rw [tensorContraction_sum p q]
  simp [hf, Finset.sum_ite_eq']

/-- A length-rank decomposition has two independent families. The factor
spans are the images of the two contraction maps and so depend only on the tensor. -/
theorem tensor_fullRank_factor_spans (T : V ⊗[ℚ] V) (p q : ι → V)
    (hT : T = ∑ i, p i ⊗ₜ[ℚ] q i) (hRank : tensorRank T = Fintype.card ι) :
    LinearIndependent ℚ p ∧ LinearIndependent ℚ q ∧
      Submodule.span ℚ (Set.range p) = LinearMap.range (tensorContraction T) ∧
      Submodule.span ℚ (Set.range q) =
        LinearMap.range (tensorContraction ((TensorProduct.comm ℚ V V) T)) := by
  classical
  let S := Submodule.span ℚ (Set.range p)
  let R := LinearMap.range (tensorContraction T)
  let _ : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (Set.finite_range p)
  have hIncl : R ≤ S := by
    change LinearMap.range (tensorContraction T) ≤ S
    rw [hT]
    exact tensorContraction_range_le p q
  have hmono := Submodule.finrank_mono hIncl
  have hRank' : Module.finrank ℚ R = Fintype.card ι := hRank
  have hp : LinearIndependent ℚ p :=
    linearIndependent_iff_card_le_finrank_span.mpr (by rw [← hRank']; exact hmono)
  have hEq : R = S :=
    Submodule.eq_of_le_of_finrank_le hIncl ((finrank_range_le_card p).trans_eq hRank'.symm)
  have hCoord (j : ι) : ∃ f : V →ₗ[ℚ] ℚ, ∀ i, f (q i) = if i = j then 1 else 0 := by
    have hj : p j ∈ R := hEq.symm ▸ Submodule.subset_span (Set.mem_range_self j)
    obtain ⟨f, hf⟩ := hj
    rw [hT, tensorContraction_sum p q] at hf
    have he : ∑ i, f (q i) • p i = ∑ i, (if i = j then (1 : ℚ) else 0) • p i := by
      simp only [ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hf
    have he' := hp.fintypeLinearCombination_injective
      (show (Fintype.linearCombination ℚ p) (fun i => f (q i)) =
        (Fintype.linearCombination ℚ p) (fun i => if i = j then 1 else 0) from he)
    exact ⟨f, congrFun he'⟩
  have hq : LinearIndependent ℚ q := Fintype.linearIndependent_iff.mpr fun a ha j => by
    obtain ⟨f, hf⟩ := hCoord j
    have he := congrArg f ha
    simpa [hf, smul_eq_mul, Finset.sum_ite_eq'] using he
  refine ⟨hp, hq, hEq.symm, ?_⟩
  have hSwap : (TensorProduct.comm ℚ V V) T = ∑ i, q i ⊗ₜ[ℚ] p i := by
    rw [hT, map_sum]
    simp only [TensorProduct.comm_tmul]
  rw [hSwap, tensorContraction_range_of_independent q p hp]

end Counting
