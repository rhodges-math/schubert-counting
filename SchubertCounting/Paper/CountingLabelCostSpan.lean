module

public import SchubertCounting.Paper.CountingAdmissible
public import SchubertCounting.Paper.CountingSpanDimension
public import SchubertCounting.Paper.CountingGaussTransferReal

/-! # The combined chart and anchor costs form a basis -/

@[expose] public section

namespace Counting

open Module Submodule

variable {n d b : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}

/-- Every target coordinate belongs to the span of the parameter and anchor
values, since its difference from its anchor is an exponent row. -/
theorem label_costSpan {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hL : L.IsLabel z) (ω : LowerPos n → V) (W : Fin d → V) (hω : LinearIndependent ℚ ω)
    (hrow : ∀ e, ω e - ω (L.anchor e) = ∑ i, (L.row e i : ℚ) • W i) :
    let C := Sum.elim W (ω ∘ anchorRows z L)
    LinearIndependent ℚ C ∧ span ℚ (Set.range ω) = span ℚ (Set.range C) ∧
      finrank ℚ (span ℚ (Set.range C)) = Fintype.card (LowerPos n) := by
  classical
  let C := Sum.elim W (ω ∘ anchorRows z L)
  let S := span ℚ (Set.range C)
  have hCard := Fintype.card_congr (Equiv.sumCompl (fun e : LowerPos n => L.anchor e = e))
  change Fintype.card (L.Anchor ⊕ L.NonAnchor) = Fintype.card (LowerPos n) at hCard
  rw [Fintype.card_sum, hL.card_anchor, hL.card_nonAnchor, add_comm] at hCard
  have hC : Fintype.card (Fin d ⊕ AllowedPos z) ≤ Fintype.card (LowerPos n) := by
    rw [Fintype.card_sum, Fintype.card_fin, hCard]
  have hωS (e : LowerPos n) : ω e ∈ S := by
    obtain ⟨j, hj⟩ := exists_anchorRows hL.card_anchor (hL.anchor_anchor e)
    have hs' : ω (L.anchor e) ∈ S := by
      rw [← hj]
      exact subset_span (Set.mem_range_self (Sum.inr j))
    have hs : ω e - ω (L.anchor e) ∈ S := by
      rw [hrow]
      exact S.sum_mem fun i _ => S.smul_mem _ (subset_span (Set.mem_range_self (Sum.inl i)))
    simpa only [sub_add_cancel] using S.add_mem hs hs'
  obtain ⟨_, hind, hspan⟩ := span_eq_of_containing_independent hω hC hωS
  exact ⟨hind, hspan, hspan ▸ finrank_span_eq_card hω⟩

/-- Applying an injective rational-linear realization to the lexicographic
weights gives the precise dimension needed for cyclic and scalar transfer. -/
theorem label_realCostSpan (hL : L.IsLabel z) (ω : LowerPos n → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) {δ : ℝ} (hδ : Transcendental ℚ δ) :
    let W := realPriority δ b ∘ L.values ω
    let T := realPriority δ b ∘ ω
    let C := Sum.elim W (T ∘ anchorRows z L)
    LinearIndependent ℚ C ∧ span ℚ (Set.range T) = span ℚ (Set.range C) ∧
      finrank ℚ (span ℚ (Set.range C)) = Fintype.card (LowerPos n) := by
  let f := realPriority δ b
  let T := f ∘ ω
  let W := f ∘ L.values ω
  have hT : LinearIndependent ℚ T :=
    hω.map' f (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  apply label_costSpan hL T W hT
  intro e
  by_cases he : L.anchor e = e
  · simp [he, hL.row_anchor e he]
  · change f (ω e) - f (ω (L.anchor e)) = ∑ i, (L.row e i : ℚ) • f (L.values ω i)
    rw [← map_sub, ← Label.rowVal_values hL ω he, rowVal, map_sum]
    exact Finset.sum_congr rfl fun i _ => f.map_smul _ _

end Counting
