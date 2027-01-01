module

public import SchubertCounting.Paper.CountingCharTwoGraphTranslate

/-! # Fixed anchor costs and a varying translated parameter cost -/

@[expose] public section

namespace Counting

open MvPolynomial GaussSeries

variable {E ι α : Type*} [Field E]

/-- The distinguished coordinate has cost h while the anchor costs stay fixed. -/
noncomputable def scalarShiftWeight (T : ι → ℝ) (h : ℝ) : ((Unit ⊕ ι) →₀ ℕ) →+ ℝ :=
  gaussCosts (Sum.elim (fun _ : Unit => h) T)

/-- The degree of the isolated coordinate is the varying part of a monomial cost. -/
noncomputable def scalarShiftSlope (ι : Type*) : ((Unit ⊕ ι) →₀ ℕ) →+ ℚ :=
  gaussCosts (Sum.elim (fun _ : Unit => (1 : ℚ)) (fun _ : ι => 0))

/-- Monomial values stay in the subspace containing the individual costs. -/
theorem gaussCosts_mem_submodule (c : α → ℝ) {L : Submodule ℚ ℝ}
    (hc : ∀ i, c i ∈ L) (m : α →₀ ℕ) : gaussCosts c m ∈ L := by
  simp only [gaussCosts, Finsupp.liftAddHom_apply, Finsupp.sum]
  exact L.sum_mem fun i _ => L.nsmul_mem (hc i) _

end Counting
