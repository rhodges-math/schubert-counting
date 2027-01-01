module

public import SchubertCounting.Paper.CountingSpanScaledPolynomial
public import SchubertCounting.Paper.CountingSpanRealLabels
public import SchubertCounting.Paper.CountingSpanGenericResidue

/-! # Unique least terms at independent real parameter values -/

@[expose] public section

namespace Counting

open MvPolynomial Finset

variable {K ι σ : Type*} [Field K] {ν : AddValuation K (WithTop ℝ)}

/-- A term strictly below every other term determines the value of a sum. -/
theorem value_sum_at_unique_minimum {s : Finset ι} {f : ι → K} {j : ι}
    (hj : j ∈ s) (hLt : ∀ i ∈ s, i ≠ j → ν (f j) < ν (f i)) :
    ν (∑ i ∈ s, f i) = ν (f j) := by
  classical
  exact (AddValuation.toValuation ν).map_sum_eq_of_lt hj fun i hi =>
    hLt i (Finset.mem_sdiff.mp hi).1 fun he =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr he)

/-- If the nonzero terms have distinct values, the sum has a unique least term. -/
theorem exists_value_sum_minimum {s : Finset ι} (f : ι → K)
    (hNz : ∃ i ∈ s, f i ≠ 0)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → ν (f i) = ν (f j) → i = j) :
    ∃ j ∈ s, f j ≠ 0 ∧ ν (∑ i ∈ s, f i) = ν (f j) ∧
      ∀ i ∈ s, i ≠ j → ν (f j) < ν (f i) := by
  classical
  obtain ⟨k, hk, hkz⟩ := hNz
  obtain ⟨j, hj, hMin⟩ := Finset.exists_mem_eq_inf' (f := fun i => ν (f i)) ⟨k, hk⟩
  have hLe (i) (hi : i ∈ s) : ν (f j) ≤ ν (f i) :=
    hMin.symm.trans_le (Finset.inf'_le _ hi)
  have hFin : ν (f j) < ⊤ := (hLe k hk).trans_lt (lt_top_iff_ne_top.mpr (ν.ne_top_iff.mpr hkz))
  have hjz := ν.ne_top_iff.mp hFin.ne
  have hLt (i) (hi : i ∈ s) (hne : i ≠ j) : ν (f j) < ν (f i) := by
    by_cases hiz : f i = 0
    · rw [hiz, ν.map_zero]
      exact hFin
    · exact lt_of_le_of_ne (hLe i hi) fun he => hne (hDistinct i hi j hj hiz hjz he.symm)
  exact ⟨j, hj, hjz, value_sum_at_unique_minimum hj hLt, hLt⟩

/-- The least weighted exponent is attained in the support of a nonzero polynomial. -/
theorem exists_realLowExp (W : σ → ℝ) {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    ∃ m ∈ P.support, ∀ i ∈ P.support, genericMonomialWeight W m ≤ genericMonomialWeight W i := by
  have hp := Finset.ne_empty_iff_nonempty.mp (fun he => hP (MvPolynomial.support_eq_empty.mp he))
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_inf' hp (genericMonomialWeight W)
  exact ⟨m, hm, fun _ hi => he.symm.trans_le (Finset.inf'_le _ hi)⟩

open Classical in
/-- A least exponent for the real weights. -/
noncomputable def realLowExp (W : σ → ℝ) (P : MvPolynomial σ ℂ) : σ →₀ ℕ :=
  if hP : P = 0 then 0 else Classical.choose (exists_realLowExp W hP)

/-- The weight of the least exponent. -/
noncomputable def realPolyValue (W : σ → ℝ) (P : MvPolynomial σ ℂ) : ℝ :=
  genericMonomialWeight W (realLowExp W P)

/-- The lowest exponent of a nonzero polynomial lies in its support. -/
theorem realLowExp_mem (W : σ → ℝ) {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    realLowExp W P ∈ P.support := by
  classical
  simpa only [realLowExp, dite_eq_right hP] using (Classical.choose_spec (exists_realLowExp W hP)).1

/-- The weight of a polynomial is at most the weight of each of its monomials. -/
theorem realPolyValue_le_term (W : σ → ℝ) {P : MvPolynomial σ ℂ}
    {i : σ →₀ ℕ} (hi : i ∈ P.support) : realPolyValue W P ≤ genericMonomialWeight W i := by
  classical
  have hP : P ≠ 0 := by rintro rfl; simp at hi
  simpa only [realPolyValue, realLowExp, dite_eq_right hP] using
    (Classical.choose_spec (exists_realLowExp W hP)).2 i hi

/-- Independent weights make the least exponent unique. -/
theorem realPolyValue_lt_term [Fintype σ] {W : σ → ℝ} (hW : LinearIndependent ℚ W)
    {P : MvPolynomial σ ℂ}
    {i : σ →₀ ℕ} (hi : i ∈ P.support) (hne : i ≠ realLowExp W P) :
    realPolyValue W P < genericMonomialWeight W i :=
  lt_of_le_of_ne (realPolyValue_le_term W hi) fun he =>
    hne ((genericMonomialWeight_injective_real hW he).symm)

/-- The real minimum of a polynomial is its Gauss value on the finite part. -/
theorem realPolyValue_eq_gauss (W : σ → ℝ) (P : MvPolynomial σ ℂ) :
    (weightedGauss (genericCoefficientValue ℝ) (genericMonomialWeight W) P).untopD 0 =
      realPolyValue W P := by
  classical
  by_cases hP : P = 0
  · simp [hP, weightedGauss, realPolyValue, realLowExp]
  have hTerm {m : σ →₀ ℕ} (hm : m ∈ P.support) :
      weightedTerm (genericCoefficientValue ℝ) (genericMonomialWeight W) P m =
        ↑(genericMonomialWeight W m) := by
    rw [weightedTerm, genericCoefficientValue_ne_zero (mem_support_iff.mp hm), zero_add]
  have hVal : weightedGauss (genericCoefficientValue ℝ) (genericMonomialWeight W) P =
      (realPolyValue W P : WithTop ℝ) := by
    apply le_antisymm
    · have h := weightedGauss_le_term (genericCoefficientValue ℝ) (genericMonomialWeight W) P
        (realLowExp W P)
      rwa [hTerm (realLowExp_mem W hP)] at h
    · apply Finset.le_inf_iff.mpr
      intro i hi
      rw [hTerm hi, WithTop.coe_le_coe]
      exact realPolyValue_le_term W hi
  exact congrArg (WithTop.untopD 0) hVal

/-- Every monomial weight lies in the rational span of the variable values. -/
theorem genericMonomialWeight_mem_span (W : σ → ℝ) (m : σ →₀ ℕ) :
    genericMonomialWeight W m ∈ Submodule.span ℚ (Set.range W) := by
  change m.sum (fun i k => k • W i) ∈ _
  apply Submodule.sum_mem
  intro i _
  change (m i • W i) ∈ _
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable [Algebra ℂ K] [Fintype σ]

/-- Evaluation of a nonzero polynomial at independent values has the value of its least
weighted monomial. -/
theorem aeval_realPolyValue (hv : ComplexResidue ν) {q : σ → K} (hq : ∀ i, q i ≠ 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (q i))) {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    aeval q P ≠ 0 ∧ val0 ν (aeval q P) = realPolyValue (fun i => val0 ν (q i)) P := by
  classical
  let W := fun i => val0 ν (q i)
  let m := realLowExp W P
  have hm := realLowExp_mem W hP
  have hVal (i : σ →₀ ℕ) (hi : i ∈ P.support) :
      ν (scaledTerm q P i) = ↑(genericMonomialWeight W i) := by
    rw [← coe_val0 ν (scaledTerm_ne_zero hq hi), val0_scaledTerm hv hq hi, WithTop.coe_inj]
    change _ = i.sum fun j k => k • W j
    rw [Finsupp.sum_fintype i (fun j (k : ℕ) => k • W j) (fun j => zero_nsmul (W j))]
  have hEval : aeval q P = ∑ i ∈ P.support, scaledTerm q P i := by
    rw [aeval_def, eval₂_eq']
    rfl
  have hMin := value_sum_at_unique_minimum (ν := ν) (f := scaledTerm q P) hm (by
    intro i hi hne
    rw [hVal m hm, hVal i hi, WithTop.coe_lt_coe]
    exact realPolyValue_lt_term hW hi hne)
  have hEvalVal : ν (aeval q P) = (realPolyValue W P : WithTop ℝ) := by
    rw [hEval]
    exact hMin.trans (hVal m hm)
  exact ⟨ν.ne_top_iff.mp (hEvalVal.trans_ne WithTop.coe_ne_top),
    congrArg (WithTop.untopD 0) hEvalVal⟩

end Counting
