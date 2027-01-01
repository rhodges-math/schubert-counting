module

public import SchubertCounting.Paper.CountingExamples
public import SchubertCounting.Paper.CountingFormulaSpace
public import SchubertCounting.Paper.CountingFormsBasic
public import SchubertCounting.Paper.CountingChartsOpenGroup
public import SchubertCounting.Paper.CountingResidueLabelExponent
public import SchubertCounting.Paper.CountingResidueRecoverUnique
public import SchubertCounting.SchubertIntersections.PolynomialCoefficients

/-! # The rank-three point lost when the Monge inequality is reversed -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

local notation "rev₃" => (Fin.revPerm : Equiv.Perm (Fin 3))
local notation "p₁₁" => LowerPos.mk (0 : Fin 3) 0 (by decide)
local notation "p₂₁" => LowerPos.mk (1 : Fin 3) 0 (by decide)
local notation "p₂₂" => LowerPos.mk (1 : Fin 3) 1 (by decide)
local notation "p₃₁" => LowerPos.mk (2 : Fin 3) 0 (by decide)
local notation "p₃₂" => LowerPos.mk (2 : Fin 3) 1 (by decide)

variable {K : Type*} [Field K]

private theorem rankThree_chart_one (r : ℕ → K) :
    chartMatrix (1 : Equiv.Perm (Fin 3)) 1 r = 1 := by
  have hw : insertionWord (1 : Equiv.Perm (Fin 3)) = [] := by decide
  rw [chartMatrix, hw, factorProd]

private theorem rankThree_chart_entries (r : ℕ → K) :
    chartMatrix rev₃ 1 r = !![1, 0, 0; r 0 + r 2, 1, 0; r 1 * r 2, r 1, 1] := by
  have hw : insertionWord rev₃ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] := by decide
  have hs : scanChoices rev₃ 1 = [false, false, false] := by decide
  unfold chartMatrix
  rw [hw, hs]
  simp only [factorProd, mul_one, zero_add, Nat.reduceAdd]
  change shear (1 : Fin 3) 0 (r 0) * (shear 2 1 (r 1) * shear 1 0 (r 2)) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, Matrix.one_apply]

private theorem rankThree_chart_factor (T : Matrix (Fin 3) (Fin 3) K) (hT : IsLowerTri T)
    (hD : ∀ i, T i i ≠ 0) (q : Fin 3 → K) :
    ChartSolution rev₃ 1 1 T q ↔ (∀ i, q i ≠ 0) ∧
      T = !![1, 0, 0; q 0 + q 2, 1, 0; q 1 * q 2, q 1, 1] * diagonal (fun i => T i i) := by
  have hz := (permutationCoxeterSystem 3).one_bruhatLE rev₃
  let r := xPart (paramCount rev₃ 1) q
  let X := shearX rev₃ 1 r
  let Xi := shearXInv rev₃ 1 r
  have hChart : chartMatrix rev₃ 1 r = X := by
    rw [chartMatrix_eq hz, permBlock_one, mul_one]
  have hX : X = !![1, 0, 0; q 0 + q 2, 1, 0; q 1 * q 2, q 1, 1] := by
    rw [← hChart, rankThree_chart_entries]
    rfl
  change (∀ i, q i ≠ 0) ∧ (∃ b, InUpperBorel b ∧
    T * chartMatrix 1 1 (yPart (paramCount rev₃ 1) q) = chartMatrix rev₃ 1 r * b) ↔ _
  rw [rankThree_chart_one, mul_one, hChart, ← hX]
  constructor
  · rintro ⟨hq, b, hb, h⟩
    have hXiX : Xi * X = 1 := shearXInv_mul_shearX _ _ _
    have hbEq : Xi * T = b := by rw [h, ← mul_assoc, hXiX, one_mul]
    have hbLower : IsLowerTri b := hbEq ▸ lower_mul (isLowerUni_shearXInv hz r).1 hT
    have hDiag (i : Fin 3) : T i i = b i i := by
      have hU := isLowerUni_shearX hz r
      rw [h, lower_mul_diag hU.1 hbLower, hU.2, one_mul]
    have hbD : b = diagonal (fun i => T i i) := by
      ext i j
      by_cases e : i = j
      · subst j
        simp [hDiag]
      · rw [diagonal_apply_ne _ e]
        exact (lt_or_gt_of_ne e).elim (hbLower i j) (hb.1 i j)
    exact ⟨hq, h.trans (congrArg (X * ·) hbD)⟩
  · rintro ⟨hq, h⟩
    exact ⟨hq, diagonal (fun i => T i i), inUpperBorel_diagonal hD, h⟩

/-- The three coordinates of the rank-three chart solution, in the order of the
insertion word. -/
noncomputable def missingPointParameters (T : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K :=
  ![T 1 0 / T 0 0 - T 2 0 * T 1 1 / (T 0 0 * T 2 1),
    T 2 1 / T 1 1, T 2 0 * T 1 1 / (T 0 0 * T 2 1)]

/-- The rank-three chart equations solve to the three displayed ratios and difference. -/
theorem rank_three_chart_solution_iff (T : Matrix (Fin 3) (Fin 3) K) (hT : IsLowerTri T)
    (hD : ∀ i, T i i ≠ 0) (h32 : T 2 1 ≠ 0) (q : Fin 3 → K) :
    ChartSolution rev₃ 1 1 T q ↔ (∀ i, q i ≠ 0) ∧ q = missingPointParameters T := by
  rw [rankThree_chart_factor T hT hD]
  constructor
  · rintro ⟨hq, h⟩
    have h21 : T 1 0 = (q 0 + q 2) * T 0 0 := by
      simpa [Matrix.mul_diagonal] using congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A 1 0) h
    have h31 : T 2 0 = q 1 * q 2 * T 0 0 := by
      simpa [Matrix.mul_diagonal] using congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A 2 0) h
    have h32' : T 2 1 = q 1 * T 1 1 := by
      simpa [Matrix.mul_diagonal] using congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A 2 1) h
    have hq1 : q 1 = T 2 1 / T 1 1 := (eq_div_iff (hD 1)).mpr h32'.symm
    have hq2 : q 2 = T 2 0 * T 1 1 / (T 0 0 * T 2 1) := by
      apply (eq_div_iff (mul_ne_zero (hD 0) h32)).mpr
      rw [h31, h32']
      ring
    have hq0 : q 0 = T 1 0 / T 0 0 - q 2 :=
      eq_sub_iff_add_eq.mpr ((eq_div_iff (hD 0)).mpr h21.symm)
    refine ⟨hq, ?_⟩
    funext i
    fin_cases i
    · simpa [missingPointParameters, hq2] using hq0
    · exact hq1
    · exact hq2
  · rintro ⟨hn, rfl⟩
    refine ⟨hn, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [missingPointParameters, Matrix.mul_diagonal,
        hT 0 1 (by decide), hT 0 2 (by decide), hT 1 2 (by decide)] <;>
      field_simp [hD 0, hD 1, h32]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private theorem rankThree_gap_ne (ω : LowerPos 3 → Γ) (hω : LinearIndependent ℚ ω) :
    ω p₂₁ + ω p₃₂ ≠ ω p₃₁ + ω p₂₂ := by
  intro h
  let c : LowerPos 3 →₀ ℚ :=
    Finsupp.single p₂₁ 1 + Finsupp.single p₃₂ 1 - Finsupp.single p₃₁ 1 - Finsupp.single p₂₂ 1
  have h0 : Finsupp.linearCombination ℚ ω c = 0 := by
    simp only [c, map_add, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [h]
    abel
  have hc := congrArg (fun a : LowerPos 3 →₀ ℚ => a p₂₁) (linearIndependent_iff.mp hω _ h0)
  have h31 : p₃₁ ≠ p₂₁ := by decide
  have h32 : p₃₂ ≠ p₂₁ := by decide
  have h22 : p₂₂ ≠ p₂₁ := by decide
  simp [c, Ne.symm h31, Ne.symm h32, Ne.symm h22] at hc

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private theorem rankThree_parameter_values_independent
    (ω : LowerPos 3 → Γ) (hω : LinearIndependent ℚ ω) (W : Fin 3 → Γ)
    (h0 : W 0 = ω p₂₁ - ω p₁₁) (h1 : W 1 = ω p₃₂ - ω p₂₂)
    (h2 : W 2 = ω p₃₁ + ω p₂₂ - (ω p₁₁ + ω p₃₂)) :
    LinearIndependent ℚ W := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let l : LowerPos 3 →₀ ℚ :=
    (Finsupp.single p₂₁ (c 0) - Finsupp.single p₁₁ (c 0)) +
      (Finsupp.single p₃₂ (c 1) - Finsupp.single p₂₂ (c 1)) +
      (Finsupp.single p₃₁ (c 2) + Finsupp.single p₂₂ (c 2) -
        (Finsupp.single p₁₁ (c 2) + Finsupp.single p₃₂ (c 2)))
  have hl : Finsupp.linearCombination ℚ ω l = 0 := by
    simpa only [l, Fin.sum_univ_three, h0, h1, h2, map_add, map_sub,
      Finsupp.linearCombination_single, smul_add, smul_sub] using hc
  have hCoeff := linearIndependent_iff.mp hω l hl
  have hC0 : c 0 = 0 := by
    have h := congrArg (fun a : LowerPos 3 →₀ ℚ => a p₂₁) hCoeff
    simpa [l, Finsupp.single_apply, LowerPos.ext_iff] using h
  have hC2 : c 2 = 0 := by
    have h := congrArg (fun a : LowerPos 3 →₀ ℚ => a p₃₁) hCoeff
    simpa [l, Finsupp.single_apply, LowerPos.ext_iff] using h
  have hC1 : c 1 = 0 := by
    have h := congrArg (fun a : LowerPos 3 →₀ ℚ => a p₃₂) hCoeff
    simpa [l, Finsupp.single_apply, LowerPos.ext_iff, hC2] using h
  intro i
  fin_cases i
  · exact hC0
  · exact hC1
  · exact hC2

/-- The `(123,321;321)` chart has exactly one point. The reversed strict Monge
inequality makes two parameter values equal and precludes every admissible label.
The strict Monge inequality gives the stated first value and three independent values. -/
theorem rank_three_missing_point (ν : AddValuation K (WithTop Γ))
    (T : Matrix (Fin 3) (Fin 3) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos 3, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos 3 => val0 ν (T e.row e.col))) :
    let ω (e : LowerPos 3) := val0 ν (T e.row e.col)
    let x := missingPointParameters T
    SchubertIntersections.schubertCoefficient 1 rev₃ rev₃ = 1 ∧
      (∀ q : Fin 3 → K, ChartSolution rev₃ 1 1 T q ↔ q = x) ∧
      (ω p₃₁ + ω p₂₂ < ω p₂₁ + ω p₃₂ →
        val0 ν (x 0) = val0 ν (x 2) ∧
          ¬ ∃ L : Label 3 3, L.IsLabel 1 ∧ LabelCarriesValues L ω (fun i => val0 ν (x i))) ∧
      (ω p₂₁ + ω p₃₂ < ω p₃₁ + ω p₂₂ →
        val0 ν (x 0) = ω p₂₁ - ω p₁₁ ∧ LinearIndependent ℚ (fun i => val0 ν (x i))) := by
  intro ω x
  let y := T 1 0 / T 0 0
  have hy : y ≠ 0 := div_ne_zero (hTn p₂₁) (hTn p₁₁)
  have hx1 : x 1 ≠ 0 := div_ne_zero (hTn p₃₂) (hTn p₂₂)
  have hx2 : x 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (hTn p₃₁) (hTn p₂₂)) (mul_ne_zero (hTn p₁₁) (hTn p₃₂))
  have h0 : x 0 = y - x 2 := rfl
  have hvy : val0 ν y = ω p₂₁ - ω p₁₁ := val0_div_eq ν (hTn p₂₁) (hTn p₁₁)
  have hv1 : val0 ν (x 1) = ω p₃₂ - ω p₂₂ := val0_div_eq ν (hTn p₃₂) (hTn p₂₂)
  have hv2 : val0 ν (x 2) = ω p₃₁ + ω p₂₂ - (ω p₁₁ + ω p₃₂) := by
    change val0 ν (T 2 0 * T 1 1 / (T 0 0 * T 2 1)) = _
    exact (val0_div_eq ν (mul_ne_zero (hTn p₃₁) (hTn p₂₂))
      (mul_ne_zero (hTn p₁₁) (hTn p₃₂))).trans
        (congrArg₂ (· - ·) (val0_mul ν (hTn p₃₁) (hTn p₂₂)) (val0_mul ν (hTn p₁₁) (hTn p₃₂)))
  have hGap : val0 ν y - val0 ν (x 2) = (ω p₂₁ + ω p₃₂) - (ω p₃₁ + ω p₂₂) := by
    rw [hvy, hv2]
    abel
  have hx0 : x 0 ≠ 0 := by
    rw [h0, sub_ne_zero]
    intro h
    have he := congrArg (val0 ν) h
    rw [he, sub_self] at hGap
    exact rankThree_gap_ne ω hω (sub_eq_zero.mp hGap.symm)
  have hX (i : Fin 3) : x i ≠ 0 := by
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  have hc : (SchubertIntersections.schubertCoefficient 1 rev₃ rev₃ : ℤ) = 1 := by
    rw [SchubertIntersections.schubertCoefficient_eq_structureConst,
      FinitaryPerm.ofFinite_one, SchubertPolynomial.structureConst_one_left, ite_eq_left rfl]
  refine ⟨by exact_mod_cast hc, ?_, ?_, ?_⟩
  · intro q
    rw [rank_three_chart_solution_iff T hT (fun i => hTn (LowerPos.mk i i le_rfl)) (hTn p₃₂)]
    refine ⟨And.right, ?_⟩
    rintro rfl
    exact ⟨hX, rfl⟩
  · intro h
    have hlt : val0 ν (x 2) < val0 ν y := sub_pos.mp (hGap.symm ▸ sub_pos.mpr h)
    have hEqual : val0 ν (x 0) = val0 ν (x 2) := by
      rw [h0, ← neg_sub (x 2) y, val0_neg]
      exact (val0_sub_of_lt ν hx2 hy hlt).2
    refine ⟨hEqual, ?_⟩
    rintro ⟨L, hL, hCarry⟩
    have hi := Label.anchorParamValues_independent hL ω _ hω hCarry
    have hInd : LinearIndependent ℚ (fun i => val0 ν (x i)) :=
      hi.comp Sum.inr Sum.inr_injective
    exact (by decide : (0 : Fin 3) ≠ 2) (hInd.injective hEqual)
  · intro h
    have hlt : val0 ν y < val0 ν (x 2) := sub_neg.mp (hGap.symm ▸ sub_neg.mpr h)
    have hval : val0 ν (x 0) = ω p₂₁ - ω p₁₁ := by
      rw [h0, (val0_sub_of_lt ν hy hx2 hlt).2, hvy]
    exact ⟨hval, rankThree_parameter_values_independent ω hω _ hval hv1 hv2⟩

end Counting
