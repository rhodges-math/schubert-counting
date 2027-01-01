module

public import SchubertCounting.Paper.CountingSpanTensorRank

/-! # The triangular tensor accumulated by the omissions of a chart word -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V]

/-- The integral span of a list of parameter values. -/
def chartIntegralSpan (p : List V) : AddSubgroup V :=
  AddSubgroup.closure {v | v ∈ p}

/-- A newly appended value belongs to the integral span of the extended list. -/
theorem mem_chartIntegralSpan_snoc (p : List V) (v : V) :
    v ∈ chartIntegralSpan (p ++ [v]) :=
  AddSubgroup.subset_closure (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-- The previous integral span embeds into the span after appending values. -/
theorem chartIntegralSpan_append_le (p q : List V) :
    chartIntegralSpan p ≤ chartIntegralSpan (p ++ q) :=
  AddSubgroup.closure_mono fun _ h => List.mem_append_left _ h

variable [Module ℚ V]

/-- Integral combinations of chart values belong to any submodule containing those values. -/
theorem chartIntegralSpan_le_submodule {p : List V} {S : Submodule ℚ V}
    (h : ∀ v ∈ p, v ∈ S) : chartIntegralSpan p ≤ S.toAddSubgroup :=
  (AddSubgroup.closure_le S.toAddSubgroup).mpr h

/-- Tensor columns are accumulated from left to right. In each added column the diagonal
coefficient is one and every earlier coefficient is integral. -/
inductive ChartTriangularTensor : List V → (V ⊗[ℚ] V) → Prop
  | nil : ChartTriangularTensor [] 0
  | snoc {p : List V} {t : V ⊗[ℚ] V} {u v : V} :
    ChartTriangularTensor p t → u ∈ chartIntegralSpan p →
      ChartTriangularTensor (p ++ [v]) (t + v ⊗ₜ[ℚ] v + u ⊗ₜ[ℚ] v)

/-- Two vectors in a submodule give a pure tensor in the associated tensor span. -/
theorem rowTensorSpan_tmul_mem {S : Submodule ℚ V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    u ⊗ₜ[ℚ] v ∈ rowTensorSpan S :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- The triangular tensor belongs to the tensor span of any submodule containing its values. -/
theorem ChartTriangularTensor.mem {p : List V} {t : V ⊗[ℚ] V}
    (ht : ChartTriangularTensor p t) {S : Submodule ℚ V} (hp : ∀ v ∈ p, v ∈ S) :
    t ∈ rowTensorSpan S := by
  induction ht with
  | nil => exact (rowTensorSpan S).zero_mem
  | @snoc p t u v ht hu ih =>
    have hp' : ∀ x ∈ p, x ∈ S := fun x hx => hp x (List.mem_append_left _ hx)
    have hv : v ∈ S := hp v (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hu' : u ∈ S := chartIntegralSpan_le_submodule hp' hu
    exact (rowTensorSpan S).add_mem
      ((rowTensorSpan S).add_mem (ih hp') (rowTensorSpan_tmul_mem hv hv))
      (rowTensorSpan_tmul_mem hu' hv)

end Counting
