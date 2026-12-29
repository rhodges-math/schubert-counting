import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Dimension comparison for the three lists of values -/

namespace Counting

open Module Submodule

variable {α β V : Type*} [Fintype α] [Fintype β] [AddCommGroup V] [Module ℚ V]

/-- If a family of at most as many vectors spans an independent family, both spans are equal,
the two families have equal cardinality, and the spanning family is independent. -/
theorem span_eq_of_containing_independent {p : α → V} {q : β → V}
    (hp : LinearIndependent ℚ p) (hn : Fintype.card β ≤ Fintype.card α)
    (hmem : ∀ i, p i ∈ span ℚ (Set.range q)) :
    Fintype.card β = Fintype.card α ∧ LinearIndependent ℚ q ∧
      span ℚ (Set.range p) = span ℚ (Set.range q) := by
  let U := span ℚ (Set.range p)
  let W := span ℚ (Set.range q)
  let : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range q)
  have hle : U ≤ W := span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
  have hdU : Module.finrank ℚ U = Fintype.card α := finrank_span_eq_card hp
  have hmono := Submodule.finrank_mono hle
  have hdW : Module.finrank ℚ W ≤ Fintype.card β := finrank_range_le_card q
  have hcard : Fintype.card β = Fintype.card α := by omega
  have he : U = W := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact ⟨hcard, linearIndependent_iff_card_le_finrank_span.mpr (by
    change Fintype.card β ≤ Module.finrank ℚ W
    omega), he⟩

end Counting
