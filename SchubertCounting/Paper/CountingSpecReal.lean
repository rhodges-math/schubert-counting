module

public import SchubertCounting.Paper.CountingGaussTransferPriority

/-! # Real specializations of lexicographic valuations

Lemma 5.7. For `δ > 0`, `φ_δ : ℚ^N → ℝ` is `φ_δ(v) = ∑_i v_i δ^{i-1}` (`realPriority δ N`,
with zero-based indices).

* `exists_eps_forall`: finitely many conditions, each holding on an interval `(0, ε_i)`, hold
  together on `(0, min_i ε_i)`.
* `real_specialization`: **Lemma 5.7** (i) for transcendental `δ`, `φ_δ` is injective; (ii) for a
  finite `𝓕 ⊆ ℚ^N` there is `ε > 0` such that every `δ ∈ (0, ε)` preserves the strict
  lexicographic comparisons on `𝓕`.
-/

@[expose] public section

namespace Counting.Spec

open Finset

/-- Finitely many conditions, each holding for all `δ ∈ (0, ε_i)`, hold together for all
`δ ∈ (0, ε)` with `ε = min_i ε_i`. -/
theorem exists_eps_forall {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → P i δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ i, P i δ := by
  classical
  have := Fintype.ofFinite ι
  choose e he hP using h
  let B := insert (1 : ℝ) (univ.image e)
  have hB : B.Nonempty := ⟨1, mem_insert_self _ _⟩
  refine ⟨B.min' hB, ?_, fun δ h0 hδ i => hP i δ h0 (hδ.trans_le ?_)⟩
  · apply (lt_min'_iff _ _).mpr
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact he i
  · exact min'_le B _ (mem_insert_of_mem (mem_image_of_mem e (mem_univ i)))

/-- **Lemma 5.7.** (i) If `δ` is transcendental, then `φ_δ` is injective. (ii) For every finite
`𝓕 ⊆ ℚ^N` there is `ε > 0` such that for every `δ ∈ (0, ε)` and all `v, w ∈ 𝓕` with
`v <_lex w`, `φ_δ(v) < φ_δ(w)`. -/
theorem real_specialization {b : ℕ} :
    (∀ δ : ℝ, Transcendental ℚ δ → Function.Injective (realPriority δ b)) ∧
    ∀ F : Finset (Fin b → ℚ), ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      ∀ v ∈ F, ∀ w ∈ F, toLex v < toLex w → realPriority δ b v < realPriority δ b w := by
  refine ⟨fun δ hδ => realPriority_injective hδ b, fun F => ?_⟩
  have hpair (x : (F ×ˢ F : Finset ((Fin b → ℚ) × (Fin b → ℚ)))) : ∃ ε : ℝ, 0 < ε ∧
      ∀ δ, 0 < δ → δ < ε → toLex x.1.1 < toLex x.1.2 →
        realPriority δ b x.1.1 < realPriority δ b x.1.2 := by
    by_cases hx : toLex x.1.1 < toLex x.1.2
    · obtain ⟨ε, hε, h⟩ := realPriority_lt_eventually hx
      exact ⟨ε, hε, fun δ h0 hδ _ => h δ h0 hδ⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hx h).elim⟩
  obtain ⟨ε, hε, h⟩ := exists_eps_forall hpair
  exact ⟨ε, hε, fun δ h0 hδ v hv w hw hvw => h δ h0 hδ ⟨(v, w), mem_product.mpr ⟨hv, hw⟩⟩ hvw⟩

end Counting.Spec
