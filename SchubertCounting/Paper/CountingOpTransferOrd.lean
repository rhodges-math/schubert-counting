module

public import SchubertCounting.Paper.CountingSpecCoefficientLimit
public import SchubertCounting.Paper.CountingGaussTransferNestedWeights

/-! # The order of vanishing `ord₀` at `H = 0` (proof of Proposition 5.36)

For indeterminates `H` over `K`, `ord₀ : K(H)^× → ℝ` extends the least total degree of the
nonzero homogeneous parts of a polynomial; it is the Gauss valuation trivial on `K` with every
`H`-entry of value `1` (`ordZero`).

* `ordZero_separates`: `ord₀(f) = 0` if `f(0) ≠ 0` and `ord₀(f) > 0` if `f(0) = 0`, so
  `ord₀` satisfies the hypothesis of Lemmas 5.13 and 5.15 for evaluation at `H = 0`.
* `scaledValuation_ordZero`: for `τ ≥ 0`, `τ ord₀` is the Gauss valuation trivial on `K` with
  every `H`-entry of value `τ`.
* `combineGaussCosts_gaussCosts`: the joint weights of two families of indeterminates.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Spec GaussSeries

noncomputable section

variable (K : Type*) [Field K] (σ : Type*) [Fintype σ]

/-- **`ord₀`** on `K(H)`: the Gauss valuation trivial on `K` with `ν(H_i) = 1`. -/
def ordZero : AddValuation (FractionRing (MvPolynomial σ K)) (WithTop ℝ) :=
  Counting.weightedGaussFrac zeroConstantValuation (gaussCosts fun _ : σ => (1 : ℝ))

omit [Fintype σ] in
/-- With constant weight `c` the cost is `c` times the degree. -/
theorem gaussCosts_const (c : ℝ) (m : σ →₀ ℕ) :
    gaussCosts (fun _ : σ => c) m = c * gaussCosts (fun _ : σ => (1 : ℝ)) m := by
  have h := gaussCosts_comp_hom (AddMonoidHom.mulLeft c) (fun _ : σ => (1 : ℝ))
  have h2 := congrArg (fun f : (σ →₀ ℕ) →+ ℝ => f m) h
  simpa [Function.comp_def] using h2

omit [Fintype σ] in
/-- The degree is nonnegative. -/
theorem gaussCosts_one_nonneg (m : σ →₀ ℕ) : 0 ≤ gaussCosts (fun _ : σ => (1 : ℝ)) m := by
  classical
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k m _ _ ih =>
    rw [map_add, gaussCosts_single]
    exact add_nonneg (by simp) ih

omit [Fintype σ] in
/-- A nonconstant monomial has degree at least `1`. -/
theorem one_le_gaussCosts_one {m : σ →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ gaussCosts (fun _ : σ => (1 : ℝ)) m := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hi
  have hsplit : m = Finsupp.single i (m i) + m.erase i := (Finsupp.single_add_erase i m).symm
  rw [hsplit, map_add, gaussCosts_single, nsmul_eq_mul, mul_one]
  have := gaussCosts_one_nonneg σ (m.erase i)
  have h1 : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmi
  linarith

omit [Fintype σ] in
private theorem weightedGauss_one_eq (P : MvPolynomial σ K) :
    weightedGauss zeroConstantValuation (gaussCosts fun _ : σ => (1 : ℝ)) P =
      P.support.inf fun m => ((gaussCosts (fun _ : σ => (1 : ℝ)) m : ℝ) : WithTop ℝ) := by
  refine Finset.inf_congr rfl fun m hm => ?_
  rw [weightedTerm, zeroConstantValuation_of_ne (mem_support_iff.mp hm), zero_add]

/-- `ord₀` separates the polynomials vanishing at `H = 0`. -/
theorem ordZero_separates :
    OrdSeparates (MvPolynomial.constantCoeff (σ := σ) (R := K)) (ordZero K σ) := by
  intro c hc
  rw [ordZero, weightedGaussFrac_algebraMap, weightedGauss_one_eq]
  constructor
  · intro h0
    apply le_antisymm
    · have h0m : (0 : σ →₀ ℕ) ∈ c.support := by
        rw [mem_support_iff, ← constantCoeff_eq]; exact h0
      exact (Finset.inf_le h0m).trans_eq (by simp)
    · exact Finset.le_inf fun m _ => WithTop.coe_le_coe.mpr (gaussCosts_one_nonneg σ m)
  · intro h0
    have hne : c.support.Nonempty := support_nonempty.mpr hc
    refine lt_of_lt_of_le (b := ((1 : ℝ) : WithTop ℝ)) (WithTop.coe_lt_coe.mpr one_pos) ?_
    refine Finset.le_inf fun m hm => WithTop.coe_le_coe.mpr (one_le_gaussCosts_one σ ?_)
    rintro rfl
    exact mem_support_iff.mp hm (by rw [← constantCoeff_eq]; exact h0)

/-- For `τ ≥ 0`, `τ ord₀` is the Gauss valuation trivial on `K` with `ν(H_i) = τ`. -/
theorem scaledValuation_ordZero {τ : ℝ} (hτ : 0 ≤ τ) :
    scaledValuation (ordZero K σ) τ =
      Counting.weightedGaussFrac zeroConstantValuation (gaussCosts fun _ : σ => τ) := by
  have hpoly (P : MvPolynomial σ K) :
      scaledValuation (ordZero K σ) τ (algebraMap _ (FractionRing (MvPolynomial σ K)) P) =
        weightedGauss zeroConstantValuation (gaussCosts fun _ : σ => τ) P := by
    by_cases hP : P = 0
    · subst hP
      simp [weightedGauss]
    have hne : P.support.Nonempty := support_nonempty.mpr hP
    have hx : algebraMap _ (FractionRing (MvPolynomial σ K)) P ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP
    rw [scaledValuation_apply _ hτ hx]
    have hord : ordZero K σ (algebraMap _ _ P) =
        ↑(P.support.inf' hne fun m => gaussCosts (fun _ : σ => (1 : ℝ)) m) := by
      rw [ordZero, weightedGaussFrac_algebraMap, weightedGauss_one_eq, Finset.coe_inf']
      rfl
    have hval : val0 (ordZero K σ) (algebraMap _ _ P) =
        P.support.inf' hne fun m => gaussCosts (fun _ : σ => (1 : ℝ)) m := by
      rw [val0, hord, WithTop.untopD_coe]
    rw [hval, weightedGauss]
    have hterm : (P.support.inf fun m => weightedTerm zeroConstantValuation
        (gaussCosts fun _ : σ => τ) P m) =
        ↑(P.support.inf' hne fun m => τ * gaussCosts (fun _ : σ => (1 : ℝ)) m) := by
      rw [Finset.coe_inf']
      refine Finset.inf_congr rfl fun m hm => ?_
      rw [weightedTerm, zeroConstantValuation_of_ne (mem_support_iff.mp hm), zero_add,
        gaussCosts_const]
      rfl
    have hcomp : τ * P.support.inf' hne (fun m => gaussCosts (fun _ : σ => (1 : ℝ)) m) =
        P.support.inf' hne (fun m => τ * gaussCosts (fun _ : σ => (1 : ℝ)) m) :=
      Finset.apply_inf'_eq_inf'_comp hne (fun x => τ * x) (fun x y => mul_min_of_nonneg x y hτ)
    rw [hterm, hcomp]
  ext x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) x
  rw [AddValuation.map_div, AddValuation.map_div, hpoly, hpoly, weightedGaussFrac_algebraMap,
    weightedGaussFrac_algebraMap]

omit [Fintype σ] in
/-- The joint weights of two families of indeterminates. -/
theorem combineGaussCosts_gaussCosts {τ' : Type*} (γ : σ → ℝ) (γ' : τ' → ℝ) :
    combineGaussCosts (gaussCosts γ) (gaussCosts γ') = gaussCosts (Sum.elim γ γ') := by
  classical
  apply Finsupp.addHom_ext
  intro i k
  rcases i with i | i
  · simp [combineGaussCosts, gaussCosts_single, Finsupp.sumFinsuppAddEquivProdFinsupp]
  · simp [combineGaussCosts, gaussCosts_single, Finsupp.sumFinsuppAddEquivProdFinsupp]

end

end Counting.OpTransfer
