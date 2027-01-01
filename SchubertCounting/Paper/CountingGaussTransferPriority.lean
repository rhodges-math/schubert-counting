module

public import SchubertCounting.Paper.CountingGaussTransferReal
public import Mathlib.Order.PiLex
public import Mathlib.Tactic.Ring

/-!
# Preserving finite lexicographic comparisons

Evaluation at a small positive real priority preserves each strict
comparison because the first differing coordinate gives the constant term
after removing the leading power. A finite family of comparisons therefore
admits a simultaneous transcendental real priority.
-/

@[expose] public section

namespace Counting

open Set Finset Polynomial

/-- Evaluation at the priority is the weighted sum of the coordinates. -/
theorem realPriority_apply (δ : ℝ) {b : ℕ} (w : Fin b → ℚ) :
    realPriority δ b w = ∑ i, (w i : ℝ) * δ ^ (i : ℕ) := by
  change aeval δ (∑ i : Fin b, monomial (i : ℕ) (w i)) = _
  simp [aeval_def, eval₂_monomial]

/-- Each strict lexicographic comparison holds at all sufficiently small positive priorities. -/
theorem realPriority_lt_eventually {b : ℕ} {u v : Fin b → ℚ} (hUV : toLex u < toLex v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → realPriority δ b u < realPriority δ b v := by
  classical
  obtain ⟨i, hbefore, hi⟩ := hUV
  let w := v - u
  have hpos : 0 < (w i : ℝ) := by
    have ht : 0 < w i := sub_pos.mpr hi
    exact_mod_cast ht
  let tail (δ : ℝ) : ℝ :=
    ∑ j : Fin b, if i ≤ j then (w j : ℝ) * δ ^ ((j : ℕ) - (i : ℕ)) else 0
  have hcont : Continuous tail := by
    refine continuous_finsetSum _ fun j _ => ?_
    by_cases h : i ≤ j
    · simp only [ite_eq_left h]
      exact (continuous_id.pow ((j : ℕ) - (i : ℕ))).const_mul (w j : ℝ)
    · simp only [ite_eq_right h]
      exact continuous_const
  have hval : tail 0 = (w i : ℝ) := by
    change (∑ j : Fin b, if i ≤ j then (w j : ℝ) * (0 : ℝ) ^ ((j : ℕ) - (i : ℕ)) else 0) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      by_cases h : i ≤ j
      · have hv : i < j := lt_of_le_of_ne h hij.symm
        have hn : (j : ℕ) - (i : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hv
        simp [h, zero_pow hn]
      · simp [h]
    · simp
  have hopen : IsOpen {δ : ℝ | 0 < tail δ} := isOpen_lt continuous_const hcont
  have hmem : (0 : ℝ) ∈ {δ : ℝ | 0 < tail δ} := by
    change 0 < tail 0
    rw [hval]
    exact hpos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  refine ⟨ε, hε, fun δ hδ hδ' => ?_⟩
  have hf : 0 < tail δ := hball (by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ])
  have hfactor : realPriority δ b w = δ ^ (i : ℕ) * tail δ := by
    rw [realPriority_apply]
    change (∑ j : Fin b, (w j : ℝ) * δ ^ (j : ℕ)) =
      δ ^ (i : ℕ) * ∑ j : Fin b,
        if i ≤ j then (w j : ℝ) * δ ^ ((j : ℕ) - (i : ℕ)) else 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ≤ j
    · rw [ite_eq_left h]
      have hpow : δ ^ (j : ℕ) =
          δ ^ (i : ℕ) * δ ^ ((j : ℕ) - (i : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le h]
      rw [hpow]
      ring
    · have hw : w j = 0 := sub_eq_zero.mpr (hbefore j (lt_of_not_ge h)).symm
      simp [hw, h]
  apply sub_pos.mp
  change 0 < realPriority δ b v - realPriority δ b u
  rw [← map_sub, show v - u = w from rfl, hfactor]
  exact mul_pos (pow_pos hδ _) hf

/-- A single positive transcendental priority preserves a finite list of strict
lexicographic comparisons. -/
theorem exists_realPriority_preserving {b : ℕ} (s : Finset ((Fin b → ℚ) × (Fin b → ℚ))) :
    ∃ δ : ℝ, 0 < δ ∧ Transcendental ℚ δ ∧
      ∀ x ∈ s, toLex x.1 < toLex x.2 → realPriority δ b x.1 < realPriority δ b x.2 := by
  classical
  have hlocal (x : (Fin b → ℚ) × (Fin b → ℚ)) : ∃ ε : ℝ, 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        toLex x.1 < toLex x.2 → realPriority δ b x.1 < realPriority δ b x.2 := by
    by_cases hx : toLex x.1 < toLex x.2
    · obtain ⟨ε, hε, hprog⟩ := realPriority_lt_eventually hx
      exact ⟨ε, hε, fun δ hδ hδ' _ => hprog δ hδ hδ'⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hx h).elim⟩
  choose T hT hprog using hlocal
  let B := insert (1 : ℝ) (s.image T)
  have hB : B.Nonempty := ⟨1, mem_insert_self _ _⟩
  let ε := B.min' hB
  have hε : 0 < ε := by
    apply (lt_min'_iff _ _).mpr
    intro a ha
    rcases mem_insert.mp ha with h | h
    · simp [h]
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact hT x
  obtain ⟨δ, hδ, hδ', ht⟩ := exists_transcendental_real_lt hε
  refine ⟨δ, hδ, ht, fun x hx hc => hprog x δ hδ (hδ'.trans_le ?_) hc⟩
  exact min'_le B _ (mem_insert_of_mem (mem_image_of_mem T hx))

end Counting
