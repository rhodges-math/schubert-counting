module

public import SchubertCounting.Paper.CountingPerturbEquivariantResidue
public import SchubertCounting.Paper.CountingSpanValue

/-! # Normalizing a polynomial at scaled valued parameters -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {K E σ : Type*} [Field K] [Algebra ℂ K] [Fintype σ]
variable {ν : AddValuation K (WithTop ℝ)}

/-- The coefficient of a monomial after scaling its variables. -/
noncomputable def scaledTerm (q : σ → K) (P : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : K :=
  algebraMap ℂ K (P.coeff m) * ∏ i, q i ^ m i

/-- A scaled supported coefficient is nonzero when all scaling parameters are nonzero. -/
theorem scaledTerm_ne_zero {q : σ → K} (hq : ∀ i, q i ≠ 0)
    {P : MvPolynomial σ ℂ} {m : σ →₀ ℕ} (hm : m ∈ P.support) :
    scaledTerm q P m ≠ 0 :=
  mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr (mem_support_iff.mp hm))
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq i))

omit [Algebra ℂ K] [Fintype σ] in
/-- The finite value of a product of nonzero terms is the sum of their finite values. -/
private theorem val0_finset_prod (ν : AddValuation K (WithTop ℝ)) (s : Finset σ)
    (f : σ → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    val0 ν (∏ i ∈ s, f i) = ∑ i ∈ s, val0 ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      val0_mul ν (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

omit [Algebra ℂ K] in
/-- The finite value of a natural power is the corresponding multiple of the finite value. -/
private theorem val0_natPow (ν : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) (k : ℕ) :
    val0 ν (x ^ k) = k • val0 ν x := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 ν (pow_ne_zero k hx), AddValuation.map_pow, ← coe_val0 ν hx, WithTop.coe_nsmul]

/-- Scaling a supported coefficient gives the sum of the weighted exponents. -/
theorem val0_scaledTerm (hv : ComplexResidue ν)
    {q : σ → K} (hq : ∀ i, q i ≠ 0) {P : MvPolynomial σ ℂ} {m : σ →₀ ℕ}
    (hm : m ∈ P.support) : val0 ν (scaledTerm q P m) = ∑ i, m i • val0 ν (q i) := by
  have hC : val0 ν (algebraMap ℂ K (P.coeff m)) = 0 := by
    rw [val0, hv.val_const _ (mem_support_iff.mp hm)]
    rfl
  rw [scaledTerm, val0_mul ν ((map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr
    (mem_support_iff.mp hm)) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq i)),
    hC, zero_add, val0_finset_prod ν _ _ (fun i _ => pow_ne_zero _ (hq i))]
  exact Finset.sum_congr rfl fun i _ => val0_natPow ν (hq i) _

/-- Dividing nonzero terms by a scalar with minimum value gives integral coefficients. -/
theorem scaledTerm_div_mem {q : σ → K} (hq : ∀ i, q i ≠ 0) {factor : K} (hFactor : factor ≠ 0)
    {P : MvPolynomial σ ℂ} {m : σ →₀ ℕ} (hm : m ∈ P.support)
    (hl : val0 ν factor ≤ val0 ν (scaledTerm q P m)) : scaledTerm q P m / factor ∈ valInt ν := by
  change 0 ≤ ν (scaledTerm q P m / factor)
  rw [AddValuation.map_div, ← coe_val0 ν (scaledTerm_ne_zero hq hm), ← coe_val0 ν hFactor]
  change (↑(0 : ℝ) : WithTop ℝ) ≤ ↑(val0 ν (scaledTerm q P m) - val0 ν factor)
  exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hl)

/-- A divided coefficient reduces to zero whenever the term had strictly larger value. -/
theorem scaledTerm_div_residue_zero (hv : ComplexResidue ν)
    {q : σ → K} (hq : ∀ i, q i ≠ 0) {factor : K} (hFactor : factor ≠ 0)
    {P : MvPolynomial σ ℂ} {m : σ →₀ ℕ} (hm : m ∈ P.support)
    (hl : val0 ν factor < val0 ν (scaledTerm q P m)) :
    hv.residue ⟨scaledTerm q P m / factor, scaledTerm_div_mem hq hFactor hm hl.le⟩ = 0 := by
  rw [hv.residue_eq_zero_iff]
  change 0 < ν (scaledTerm q P m / factor)
  rw [AddValuation.map_div, ← coe_val0 ν (scaledTerm_ne_zero hq hm), ← coe_val0 ν hFactor]
  change (↑(0 : ℝ) : WithTop ℝ) < ↑(val0 ν (scaledTerm q P m) - val0 ν factor)
  exact WithTop.coe_lt_coe.mpr (sub_pos.mpr hl)

/-- A scaled polynomial with its evaluation and monomial reduction. -/
structure ScaledPolyForm (hv : ComplexResidue ν) (P : MvPolynomial σ ℂ)
    (q : σ → K) (m : σ →₀ ℕ) where
  /-- The leading scaled coefficient used to divide the polynomial. -/
  factor : K
  /-- The factor is nonzero. -/
  factor_ne : factor ≠ 0
  /-- The factor is the original scaled coefficient at the least term. -/
  factor_eq : factor = scaledTerm q P m
  /-- The scaled polynomial with integral coefficients after division. -/
  normalized : MvPolynomial σ (valInt ν)
  /-- Reduction gives the least monomial with coefficient one. -/
  normalized_red : normalized.map hv.residue = monomial m 1
  /-- The exact coefficient description on the support of the polynomial. -/
  normalized_eq : normalized.map (valInt ν).subtype =
    ∑ i ∈ P.support, monomial i (scaledTerm q P i / factor)

/-- Dividing by a unique least scaled term produces the normalized polynomial. -/
theorem exists_scaledPolyForm (hv : ComplexResidue ν) (P : MvPolynomial σ ℂ)
    {q : σ → K} (hq : ∀ i, q i ≠ 0) {m : σ →₀ ℕ} (hm : m ∈ P.support)
    (hmin : ∀ i ∈ P.support, i ≠ m → val0 ν (scaledTerm q P m) < val0 ν (scaledTerm q P i)) :
    Nonempty (ScaledPolyForm hv P q m) := by
  classical
  let factor := scaledTerm q P m
  have hFactor : factor ≠ 0 := scaledTerm_ne_zero hq hm
  have hl (i : σ →₀ ℕ) (hi : i ∈ P.support) : val0 ν factor ≤ val0 ν (scaledTerm q P i) := by
    by_cases he : i = m
    · subst i
      exact le_rfl
    · exact (hmin i hi he).le
  let c (i : σ →₀ ℕ) (hi : i ∈ P.support) : valInt ν :=
    ⟨scaledTerm q P i / factor, scaledTerm_div_mem hq hFactor hi (hl i hi)⟩
  let Q : MvPolynomial σ (valInt ν) := ∑ i ∈ P.support.attach, monomial i.val (c i.val i.property)
  refine ⟨⟨factor, hFactor, rfl, Q, ?_, ?_⟩⟩
  · dsimp only [Q]
    rw [map_sum, Finset.sum_eq_single ⟨m, hm⟩]
    · rw [MvPolynomial.map_monomial]
      have hc : c m hm = 1 := Subtype.ext (div_self hFactor)
      rw [hc, map_one]
    · intro i _ hi
      have hi' : i.val ≠ m := fun e => hi (Subtype.ext e)
      have hzero : hv.residue (c i.val i.property) = 0 :=
        scaledTerm_div_residue_zero hv hq hFactor i.property (hmin i.val i.property hi')
      rw [MvPolynomial.map_monomial, hzero, monomial_zero]
    · exact fun h => (h (Finset.mem_attach _ _)).elim
  · dsimp only [Q]
    rw [map_sum, ← Finset.sum_attach P.support (fun i => monomial i (scaledTerm q P i / factor))]
    exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.map_monomial]; rfl

variable [Field E] [Algebra K E] [Algebra ℂ E] [IsScalarTower ℂ K E]

/-- The normalized polynomial gives the right value after substitution in any extension field. -/
theorem ScaledPolyForm.eval_eq {hv : ComplexResidue ν} {P : MvPolynomial σ ℂ}
    {q : σ → K} {m : σ →₀ ℕ} (A : ScaledPolyForm hv P q m) (r : σ → E) :
    aeval (fun i => algebraMap K E (q i) * r i) P =
      algebraMap K E A.factor *
        eval₂ ((algebraMap K E).comp (valInt ν).subtype) r A.normalized := by
  rw [aeval_def, MvPolynomial.eval₂_eq', ← MvPolynomial.eval₂_map,
    A.normalized_eq]
  change _ = algebraMap K E A.factor * eval₂Hom (algebraMap K E) r _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = algebraMap K E A.factor * eval₂ (algebraMap K E) r _
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [scaledTerm, map_div₀, map_mul, map_prod, ← IsScalarTower.algebraMap_apply ℂ K E]
  simp only [mul_pow, map_pow, Finset.prod_mul_distrib]
  have hmap : algebraMap K E A.factor ≠ 0 := (map_ne_zero (algebraMap K E)).2 A.factor_ne
  field_simp [hmap]

end Counting
