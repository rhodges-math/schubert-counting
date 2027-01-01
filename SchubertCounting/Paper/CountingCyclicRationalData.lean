module

public import SchubertCounting.Paper.CountingPerturbCompareField
public import SchubertCounting.Paper.CountingFormulaEquations

/-! # Rational coordinates and their values in a label fiber -/

@[expose] public section

namespace Counting

open Matrix SeriesFields IterPuiseux MvPolynomial BruhatIntervals.TypeA

variable {n b d : ℕ}

/-- The parameter values and anchor values together are independent. -/
theorem Label.linearIndependent_values_and_anchors {z : Equiv.Perm (Fin n)}
    {L : Label n d} {ω : LowerPos n → Fin b → ℚ}
    (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (hd : Fintype.card (AllowedPos z) + d = numLower n) :
    LinearIndependent ℚ (Sum.elim (L.values ω) (ω ∘ anchorRows z L)) := by
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_sum, Fintype.card_fin, Nat.add_comm,
      hd]
  have hdim : numLower n = Module.finrank ℚ (Submodule.span ℚ (Set.range ω)) :=
    linearIndependent_iff_card_eq_finrank_span.mp hω
  rw [hdim]
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨e, rfl⟩
  let S := Submodule.span ℚ (Set.range (Sum.elim (L.values ω) (ω ∘ anchorRows z L)))
  change ω e ∈ S
  obtain ⟨f, hf⟩ := exists_anchorRows hL.card_anchor (hL.anchor_anchor e)
  have hA : ω (L.anchor e) ∈ S := Submodule.subset_span ⟨Sum.inr f, congrArg ω hf⟩
  by_cases he : L.anchor e = e
  · rwa [he] at hA
  have hSpan : Submodule.span ℚ (Set.range (L.values ω)) ≤ S := by
    apply Submodule.span_mono
    rintro v ⟨i, hi⟩
    exact ⟨Sum.inl i, hi⟩
  have hDiff : ω e - ω (L.anchor e) ∈ S := by
    rw [← L.rowVal_values hL ω he]
    exact hSpan (rowVal_mem_span _ _)
  simpa only [sub_add_cancel] using S.add_mem hDiff hA

/-- A rational function over the constants has the same value at two lists with the
same independent coordinate values. -/
theorem valVec_evalFrac_eq_of_values {q r : Fin d → IterPuiseux b}
    (hq : ∀ i, q i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hIq : LinearIndependent ℚ fun i => valVec b (q i))
    (hIr : LinearIndependent ℚ fun i => valVec b (r i))
    (hVal : (fun i => valVec b (q i)) = fun i => valVec b (r i))
    (f : FractionRing (MvPolynomial (Fin d) ℂ)) :
    valVec b (evalFrac hq hIq f) = valVec b (evalFrac hr hIr f) := by
  obtain ⟨A, B, hB, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin d) ℂ) f
  by_cases hA : A = 0
  · subst A
    simp
  have hEval {x : Fin d → IterPuiseux b} (hx : ∀ i, x i ≠ 0)
      (hIx : LinearIndependent ℚ fun i => valVec b (x i)) :
      valVec b (evalFrac hx hIx
        (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)) A /
          algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)) B)) =
        polyVec (fun i => valVec b (x i)) A - polyVec (fun i => valVec b (x i)) B := by
    obtain ⟨hA', hAVal⟩ := aeval_valVec hx hIx hA
    obtain ⟨hB', hBVal⟩ := aeval_valVec hx hIx (nonZeroDivisors.ne_zero hB)
    rw [map_div₀, evalFrac, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [div_eq_mul_inv, valVec_mul b hA' (inv_ne_zero hB'), valVec_inv b hB', hAVal, hBVal,
        sub_eq_add_neg]
  rw [hEval hq hIq, hEval hr hIr, hVal]

section Target

variable {a a' z : Equiv.Perm (Fin n)} {K K' : Type*} [Field K] [Field K']
  [Algebra ℂ K] [Algebra ℂ K']
variable {L : Label n (numParams a a' z)}

/-- The graph formula recovers a solution's target from the anchor entries. -/
theorem centerTarget_eq_of_chartSolution
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {g : Matrix (Fin n) (Fin n) K} (hLower : ∀ i j, i < j → g i j = 0) (hDiag : ∀ i, g i i ≠ 0)
    {q : Fin (numParams a a' z) → K} (hq : ChartSolution a a' z g q)
    (hDet : aeval q (anchorDet a a' z L) ≠ 0) :
    centerTarget a a' z L q (fun f => g (anchorRows z L f).row (anchorRows z L f).col) = g := by
  have h := (chartSolution_iff_equations ha ha' hLower hDiag L hq.1 hDet).mp hq
  ext i j
  by_cases hij : j ≤ i
  · let e := LowerPos.mk i j hij
    have he := h e
    change aeval q (anchorDet a a' z L) * g i j = _ at he
    change centerTarget a a' z L q _ e.row e.col = g i j
    rw [centerTarget_apply, centerEntry]
    apply mul_left_cancel₀ hDet
    rw [Finset.mul_sum, he]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [graphEntry, ← mul_assoc, mul_div_cancel₀ _ hDet]
  · rw [centerTarget_upper L q _ (lt_of_not_ge hij), hLower i j (lt_of_not_ge hij)]

/-- The rational graph construction commutes with field embeddings over the constants. -/
theorem centerTarget_map_algebra (f : K →ₐ[ℂ] K') (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) :
    (centerTarget a a' z L q t).map f =
      centerTarget a a' z L (f ∘ q) (f ∘ t) := by
  ext i j
  by_cases hij : j ≤ i
  · simp only [Matrix.map_apply, centerTarget, hij, ↓reduceDIte, centerEntry, graphEntry,
      map_sum, map_mul, map_div₀, MvPolynomial.comp_aeval_apply, Function.comp_apply]
    rfl
  · simp only [Matrix.map_apply, centerTarget, hij, ↓reduceDIte, map_zero]

end Target

end Counting
