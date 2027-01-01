module

public import SchubertCounting.Paper.CountingRankSevenStd
public import SchubertCounting.Paper.CountingRankSevenQuad
public import SchubertCounting.Paper.CountingRankSevenCount
public import SchubertCounting.Paper.CountingResidueComplexFormula

/-!
# Remark 5.26: the consistent labels depend on the basis

For `w = (2154376, 1432765; 4571263)` the basis (6.18) has exactly the three consistent labels
`L₁, L₂, L₃`, each of weight one, while the strictly Monge basis `quadWeight` has exactly the
two consistent labels `L₃, L₄`, of weights one and two. The two sets share exactly `L₃`.

The consistency of the five pairs is certified in `CountingRankSevenStd` and
`CountingRankSevenQuad`. That no other label is consistent follows from Theorem 1.5: for either
basis the weights of the consistent labels sum to `c_{u,v}^w = 3`, and the listed labels
already reach this sum.
-/

@[expose] public section

namespace Counting.RankSeven

open Classical SchubertIntersections

attribute [local irreducible] sevenLabel numParams IsConsistent consistentLabels

private theorem eq_of_subset_of_sum {α : Type*} (S T : Finset α) (f : α → ℕ)
    (hT : T ⊆ S) (hsum : ∑ x ∈ S, f x = ∑ x ∈ T, f x) (hpos : ∀ x ∈ S, 0 < f x) : S = T := by
  have h := Finset.sum_sdiff hT (f := f)
  have h0 : ∑ x ∈ S \ T, f x = 0 := by omega
  have he : S \ T = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have := (Finset.sum_eq_zero_iff.1 h0) x hx
    exact (hpos x (Finset.mem_sdiff.1 hx).1).ne' this
  exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.1 he) hT

private theorem formulaSum_seven {b : ℕ} (ω : LowerPos 7 → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω) :
    formulaSum sevenA sevenB sevenZ ω = 3 :=
  (schubertCoefficient_eq_residueFormulaSum sevenU sevenV sevenW seven_balanced
    seven_bruhat.1 seven_bruhat.2 ω hω hm).symm.trans seven_schubertCoefficient

private theorem weight_pos_of_mem {b : ℕ} (ω : LowerPos 7 → Fin b → ℚ) :
    ∀ L ∈ consistentLabels sevenA sevenB sevenZ ω, 0 < L.weight := by
  intro L hL
  have hdet := ((mem_consistentLabels sevenA sevenB sevenZ ω).1 hL).1.det_ne
  exact Int.natAbs_pos.2 hdet

private theorem exhaust {b : ℕ} (ω : LowerPos 7 → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (hm : IsStrictMonge ω) (T : Finset (Fin 4))
    (hcons : ∀ k ∈ T, IsConsistent sevenA sevenB sevenZ ω (sevenLabel k))
    (hsum : ∑ k ∈ T, (sevenLabel k).weight = 3) :
    consistentLabels sevenA sevenB sevenZ ω = T.image sevenLabel := by
  refine eq_of_subset_of_sum _ _ Label.weight ?_ ?_ (weight_pos_of_mem ω)
  · intro L hL
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hL
    exact (mem_consistentLabels sevenA sevenB sevenZ ω).2 ⟨sevenLabel_isLabel k, hcons k hk⟩
  · rw [Finset.sum_image (fun x _ y _ h => sevenLabel_injective h), hsum]
    exact formulaSum_seven ω hω hm

/-- **Remark 5.26, basis (6.18).** Exactly `L₁, L₂, L₃` are consistent with respect to (6.18). -/
theorem seven_consistentLabels_std :
    consistentLabels sevenA sevenB sevenZ stdWeight =
      {sevenLabel 0, sevenLabel 1, sevenLabel 2} := by
  have h := exhaust stdWeight linearIndependent_stdWeight isStrictMonge_stdWeight {0, 1, 2}
    (by
      rw [stdWeight_seven]
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact sevenLabel_consistent_std0
      · exact sevenLabel_consistent_std1
      · exact sevenLabel_consistent_std2)
    (by simp only [sevenLabel_weight]; decide)
  rw [h]
  simp

/-- **Remark 5.26, second basis.** Exactly `L₃, L₄` are consistent with respect to
`quadWeight`. -/
theorem seven_consistentLabels_quad :
    consistentLabels sevenA sevenB sevenZ quadWeight = {sevenLabel 2, sevenLabel 3} := by
  have h := exhaust quadWeight linearIndependent_quadWeight isStrictMonge_quadWeight {2, 3}
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact sevenLabel_consistent_quad2
      · exact sevenLabel_consistent_quad3)
    (by simp only [sevenLabel_weight]; decide)
  rw [h]
  simp

/-- **Remark 5.26.** For `w = (2154376, 1432765; 4571263)`, with `c_{u,v}^w = 3`: the basis
(6.18) has exactly the three consistent labels `L₁, L₂, L₃`, each of weight one; the linearly
independent strictly Monge basis `quadWeight` has exactly the two consistent labels `L₃, L₄`, of
weights one and two; the four labels are distinct, and the two sets share exactly `L₃`. -/
theorem remark_basis_dependence :
    schubertCoefficient sevenU sevenV sevenW = 3 ∧
      consistentLabels sevenA sevenB sevenZ stdWeight =
        {sevenLabel 0, sevenLabel 1, sevenLabel 2} ∧
      (sevenLabel 0).weight = 1 ∧ (sevenLabel 1).weight = 1 ∧ (sevenLabel 2).weight = 1 ∧
      LinearIndependent ℚ quadWeight ∧ IsStrictMonge quadWeight ∧
      consistentLabels sevenA sevenB sevenZ quadWeight = {sevenLabel 2, sevenLabel 3} ∧
      (sevenLabel 3).weight = 2 ∧ Function.Injective sevenLabel ∧
      consistentLabels sevenA sevenB sevenZ stdWeight ∩
          consistentLabels sevenA sevenB sevenZ quadWeight = {sevenLabel 2} := by
  refine ⟨seven_schubertCoefficient, seven_consistentLabels_std, sevenLabel_weight 0,
    sevenLabel_weight 1, sevenLabel_weight 2, linearIndependent_quadWeight,
    isStrictMonge_quadWeight, seven_consistentLabels_quad, sevenLabel_weight 3,
    sevenLabel_injective, ?_⟩
  rw [seven_consistentLabels_std, seven_consistentLabels_quad]
  ext L
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl | rfl⟩
    · rfl
    · rename_i h
      rcases h with h | h | h <;> exact absurd (sevenLabel_injective h) (by decide)
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

end Counting.RankSeven
