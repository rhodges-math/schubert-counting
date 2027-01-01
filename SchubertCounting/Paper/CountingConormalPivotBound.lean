module

public import SchubertCounting.Paper.CountingConormalFrameEquations
public import SchubertCounting.Paper.CountingConormalFrameBound
public import SchubertCounting.FlagVarieties.TypeA.Permutations.AdjacentLength

/-! # The conormal dimension bound in flag charts -/

@[expose] public section

namespace Counting

open Schubert Schubert.Geometry
open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix (Fin n) (Fin n) L

/-- Positions of the free entries in a pivot frame for a complete flag. -/
abbrev FlagChartIndex (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

/-- The number of flag chart coordinates is the length of the reversing permutation. -/
theorem card_flagChartIndex :
    Fintype.card (FlagChartIndex n) = FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [FinPermutation.length, FinPermutation.inversionSet_revPerm, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine ⟨fun p => ⟨p.val.swap, ?_⟩, fun p => ⟨p.val.swap, ?_⟩,
    fun p => Subtype.ext rfl, fun p => Subtype.ext rfl⟩
  · simp only [FinPermutation.increasingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact p.prop
  · exact (Finset.mem_filter.mp p.prop).2

private theorem pivot_covector_mem (B : IntermediateField K L) (G ξ : Mat)
    (w : Equiv.Perm (Fin n)) (hdiag : ∀ i, G (w i) i = 1)
    (hup : ∀ i j, i < j → G (w i) j = 0)
    (hG : ∀ i j, G (w i) j ∈ B) (hξ : ∀ i j, j < i → ξ (w i) j ∈ B)
    (hlower : ∀ i j : Fin n, j ≤ i → (ξᵀ * G) i j = 0) :
    ∀ i j, ξ (w j) i ∈ B := by
  classical
  intro i
  suffices h : ∀ t : ℕ, ∀ j : Fin n, n - j.val = t → ξ (w j) i ∈ B from
    fun j => h _ j rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro j hj
    by_cases hj' : i < j
    · exact hξ j i hj'
    let f (k : Fin n) := ξ (w k) i * G (w k) j
    have hs : ∑ k, f k = 0 := by
      calc
        _ = ∑ k, ξ k i * G k j := Equiv.sum_comp w (fun k => ξ k i * G k j)
        _ = _ := hlower i j (le_of_not_gt hj')
    have hfj : f j = ξ (w j) i := by simp only [f, hdiag, mul_one]
    rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ j), hfj] at hs
    rw [eq_neg_of_add_eq_zero_right hs]
    apply B.neg_mem
    apply B.sum_mem
    intro k hk
    by_cases hkj : k < j
    · rw [show f k = 0 by simp only [f, hup k j hkj, mul_zero]]
      exact B.zero_mem
    have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hkj)
      (Finset.mem_erase.mp hk).1.symm
    apply B.mul_mem _ (hG k j)
    exact ih _ (by have hkv := k.isLt; have hl : j.val < k.val := hjk; omega) k rfl

/-- On a pivot chart, the diagonal and upper entries of the frame are prescribed.
The strictly lower entries and their cotangent coordinates generate the same
field as the entire frame and conormal matrices. -/
private theorem pivot_conormal_generators (G ξ : ι → Mat) (w : ι → Equiv.Perm (Fin n))
    (hdiag : ∀ a i, G a (w a i) i = 1)
    (hup : ∀ a i j, i < j → G a (w a i) j = 0)
    (h : FrameConormal G ξ)
    (hgen : IntermediateField.adjoin K
      (Set.range (fun p : ι × Fin n × Fin n => G p.1 p.2.1 p.2.2) ∪
        Set.range (fun p : ι × Fin n × Fin n => ξ p.1 p.2.1 p.2.2)) = ⊤) :
    IntermediateField.adjoin K
      (Set.range (fun p : ι × FlagChartIndex n => G p.1 (w p.1 p.2.val.1) p.2.val.2) ∪
        Set.range (fun p : ι × FlagChartIndex n => ξ p.1 (w p.1 p.2.val.1) p.2.val.2)) = ⊤ := by
  let B := IntermediateField.adjoin K
    (Set.range (fun p : ι × FlagChartIndex n => G p.1 (w p.1 p.2.val.1) p.2.val.2) ∪
      Set.range (fun p : ι × FlagChartIndex n => ξ p.1 (w p.1 p.2.val.1) p.2.val.2))
  have hx (a : ι) (i j : Fin n) : G a (w a i) j ∈ B := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [hup a i j hlt]
      exact B.zero_mem
    · rw [hdiag]
      exact B.one_mem
    · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨(a, ⟨(i, j), hgt⟩), rfl⟩)
  have hy (a : ι) (i j : Fin n) : ξ a (w a j) i ∈ B :=
    pivot_covector_mem B (G a) (ξ a) (w a) (hdiag a) (hup a) (hx a)
      (fun r c hc => IntermediateField.subset_adjoin K _ (Or.inr ⟨(a, ⟨(r, c), hc⟩), rfl⟩))
      (h.lowering a) i j
  apply top_unique
  rw [← hgen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (⟨⟨a, i, j⟩, rfl⟩ | ⟨⟨a, i, j⟩, rfl⟩)
  · change G a i j ∈ B
    simpa only [Equiv.apply_symm_apply] using hx a ((w a).symm i) j
  · change ξ a i j ∈ B
    simpa only [Equiv.apply_symm_apply] using hy a j ((w a).symm i)

private theorem pivot_conormal_one_form (G ξ : ι → Mat) (w : ι → Equiv.Perm (Fin n))
    (hdiag : ∀ a i, G a (w a i) i = 1) (hup : ∀ a i j, i < j → G a (w a i) j = 0)
    (D : Derivation K L L) :
    (∑ p : ι × FlagChartIndex n, ξ p.1 (w p.1 p.2.val.1) p.2.val.2 *
      D (G p.1 (w p.1 p.2.val.1) p.2.val.2)) =
      ∑ a, ∑ i, ∑ j, ξ a i j * D (G a i j) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let f (p : Fin n × Fin n) := ξ a (w a p.1) p.2 * D (G a (w a p.1) p.2)
  change (∑ p : FlagChartIndex n, f p.val) = _
  have hsub : (Finset.univ : Finset (FlagChartIndex n)) =
      (Finset.univ : Finset (Fin n × Fin n)).subtype (fun p => p.2 < p.1) := by
    ext p
    simp
  rw [hsub, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, f (i, j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [not_lt_of_gt hij, ite_false, f, hup a i j hij, map_zero, mul_zero]
      · simp only [lt_irrefl, ite_false, f, hdiag, Derivation.map_one_eq_zero, mul_zero]
      · simp only [hji, ite_true]
    _ = _ := Equiv.sum_comp (w a) (fun i => ∑ j, ξ a i j * D (G a i j))

/-- With normalized flag frames, the dimension of the conormal locus is bounded by
the dimension of the product of complete flag varieties. -/
theorem conormal_pivot_frames_trdeg_le [PerfectField K]
    (G ξ : ι → Mat) (hG : ∀ a, IsUnit (G a)) (w : ι → Equiv.Perm (Fin n))
    (hdiag : ∀ a i, G a (w a i) i = 1) (hup : ∀ a i j, i < j → G a (w a i) j = 0)
    (h : FrameConormal G ξ)
    (hgen : IntermediateField.adjoin K
      (Set.range (fun p : ι × Fin n × Fin n => G p.1 p.2.1 p.2.2) ∪
        Set.range (fun p : ι × Fin n × Fin n => ξ p.1 p.2.1 p.2.2)) = ⊤) :
    (Algebra.trdeg K L).toNat ≤ Fintype.card ι *
      FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) := by
  let x (p : ι × FlagChartIndex n) := G p.1 (w p.1 p.2.val.1) p.2.val.2
  let y (p : ι × FlagChartIndex n) := ξ p.1 (w p.1 p.2.val.1) p.2.val.2
  have hgen' : IntermediateField.adjoin K (Set.range x ∪ Set.range y) = ⊤ :=
    pivot_conormal_generators G ξ w hdiag hup h hgen
  obtain ⟨hl, hs, hw⟩ := (frameConormal_iff G ξ hG).mp h
  obtain ⟨F, hF⟩ := exists_flag_of_zero_products _ hw
  have hθ (D : Derivation K L L) : ∑ p, y p * D (x p) = 0 :=
    (pivot_conormal_one_form G ξ w hdiag hup D).trans
      (conormal_frames_one_form G ξ hG F hF hl hs D)
  have hfin : (⊤ : IntermediateField K L).FG := hgen' ▸
    IntermediateField.fg_adjoin_of_finite (F := K) ((Set.finite_range x).union (Set.finite_range y))
  let : Algebra.EssFiniteType K L := IntermediateField.fg_top_iff.mp hfin
  rw [← finrank_derivation_eq_trdeg K L, ← card_flagChartIndex]
  simpa only [Fintype.card_prod] using cotangent_finrank_le x y hgen' hθ

end Counting
