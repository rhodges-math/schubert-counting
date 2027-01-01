module

public import SchubertCounting.Paper.CountingRankForestConsistency
public import SchubertCounting.Paper.CountingFormulaEval
public import SchubertCounting.Paper.CountingVectorsCostsInt

/-! # Agreement of the forest valuation test with the manuscript's consistency test -/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
  {ω : LowerPos n → Fin b → ℚ} {T : Matrix (Fin n) (Fin n) (IterPuiseux b)}
  {q : Fin (numParams a a' z) → IterPuiseux b} {L : Label n (numParams a a' z)}

private theorem valVec_div_ne {f g : IterPuiseux b} (hf : f ≠ 0) (hg : g ≠ 0) :
    valVec b (f / g) = valVec b f - valVec b g := by
  rw [div_eq_mul_inv, valVec_mul b hf (inv_ne_zero hg), valVec_inv b hg, sub_eq_add_neg]

/-- Evaluating a Cramer ratio at its prescribed values gives the lexicographic
value in the paper, including infinity for an identically zero numerator. -/
theorem val_labelCramerRatio_eq_hatVal
    (hL : L.IsLabel z) (hT : IsValuedTarget ω T) (hq : ∀ i, q i ≠ 0)
    (hω : LinearIndependent ℚ ω) (hW : ∀ i, valVec b (q i) = L.values ω i)
    (hD : anchorDet a a' z L ≠ 0) (e : LowerPos n) (j : AllowedPos z) :
    val b (labelCramerRatio ℂ L T q e j) = hatVal a a' z ω L e j := by
  let D := anchorDet a a' z L
  let N := cramerNum a a' z L e j
  let t := anchorRows z L j
  have hInd : LinearIndependent ℚ (fun i => valVec b (q i)) := by
    rw [funext hW]
    exact L.linearIndependent_values hL hω
  have heval (P : MvPolynomial (Fin (numParams a a' z)) ℂ) (hP : P ≠ 0) :
      aeval q P ≠ 0 ∧ valVec b (aeval q P) = polyVec (L.values ω) P := by
    rw [← funext hW]
    exact aeval_valVec hq hInd hP
  obtain ⟨hDz, hDv⟩ := heval D hD
  have hDo : anchorDetOver a a' z ℂ L = D := anchorDetZ_map a a' z L
  have hNo : cramerNumOver a a' z ℂ L e j = N := cramerNumZ_map a a' z L e j
  rw [labelCramerRatio, hDo, hNo, hatVal]
  change val b ((T t.row t.col / T e.row e.col) * (aeval q N / aeval q D)) =
    if N = 0 then ⊤ else _
  split_ifs with hN
  · rw [hN, map_zero, zero_div, mul_zero, AddValuation.map_zero]
  · obtain ⟨hNz, hNv⟩ := heval N hN
    have ht := hT.2 t
    have he := hT.2 e
    have hA := div_ne_zero ht.1 he.1
    have hB := div_ne_zero hNz hDz
    rw [val_of_ne_zero b (mul_ne_zero hA hB), valVec_mul b hA hB,
      valVec_div_ne ht.1 he.1, valVec_div_ne hNz hDz, ht.2, he.2, hNv, hDv, monoVal_eq hL]
    apply congrArg (fun v : Fin b → ℚ => ((toLex v : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))))
    abel

/-- The evaluated nonanchor tests imply consistency in the appendix, since
the anchor rows of the normalized graph form the identity. -/
theorem isConsistent_of_puiseux_consistentAt
    (hL : L.IsLabel z) (hT : IsValuedTarget ω T) (hq : ∀ i, q i ≠ 0)
    (hω : LinearIndependent ℚ ω) (hW : ∀ i, valVec b (q i) = L.values ω i)
    (hC : LabelConsistentAt (k := ℂ) (val b) L hL T q) :
    IsConsistent a a' z ω L := by
  have hD : anchorDet a a' z L ≠ 0 := (anchorDetZ_map a a' z L).symm.trans_ne hC.anchorDet_ne
  refine ⟨hD, fun e j => ?_⟩
  by_cases he : L.anchor e = e
  · obtain ⟨f, hf⟩ := exists_anchorRows hL.card_anchor he
    have hn := anchorRows_injective hL.card_anchor
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hj : j = f := hn (h.trans (he.trans hf.symm))
      subst j
      rw [← hf, hatVal, cramerNum_anchorRows, ite_eq_left rfl, ite_eq_right hD, monoVal_eq hL]
      simp
    · have hj : f ≠ j := fun hfj => h (hfj ▸ (hf.trans he.symm))
      rw [← hf, hatVal, cramerNum_anchorRows, ite_eq_right hj, ite_eq_left rfl]
      exact WithTop.coe_lt_top _
  · obtain ⟨i, hi⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
    rw [← val_labelCramerRatio_eq_hatVal hL hT hq hω hW hD]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hj : j = labelCol hL e := anchorRows_injective hL.card_anchor
        (h.trans (anchorRows_labelCol hL e).symm)
      rw [hj, ← hi]
      exact hC.ratio_anchor i
    · have hj : j ≠ labelCol hL e := fun h' => h (h' ▸ (anchorRows_labelCol hL e))
      rw [← hi] at hj ⊢
      exact hC.ratio_other i j hj

end Counting
