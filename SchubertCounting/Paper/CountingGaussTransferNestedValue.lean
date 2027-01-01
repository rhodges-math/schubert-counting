module

public import SchubertCounting.Paper.CountingGaussTransferNestedFraction

/-! Gauss values are preserved when independent variables of cost zero
are placed in the coefficient field. -/

@[expose] public section

namespace Counting.GaussSeries

open MvPolynomial

variable {F σ τ : Type*} [Field F]

local notation "P" => MvPolynomial (σ ⊕ τ) F
local notation "C₀" => MvPolynomial τ F
local notation "C₁" => FractionRing (MvPolynomial τ F)
local notation "N" => MvPolynomial σ (FractionRing (MvPolynomial τ F))
local notation "RF" => FractionRing (MvPolynomial (σ ⊕ τ) F)
local notation "NF" => FractionRing (MvPolynomial σ (FractionRing (MvPolynomial τ F)))
local notation "E" => (Finsupp.sumFinsuppAddEquivProdFinsupp :
  (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ))

/-- Extend the Gauss cost by giving the coefficient variables cost zero. -/
noncomputable def extendCoefficientCost (w : (σ →₀ ℕ) →+ ℝ) : (σ ⊕ τ →₀ ℕ) →+ ℝ :=
  w.comp ((AddMonoidHom.fst (σ →₀ ℕ) (τ →₀ ℕ)).comp (E).toAddMonoidHom)

private theorem sumAlgEquiv_coeff_pair (p : P) (m : σ →₀ ℕ) (l : τ →₀ ℕ) :
    (((sumAlgEquiv F σ τ) p).coeff m).coeff l = p.coeff ((E).symm (m, l)) := by
  change (AddMonoidAlgebra.domCongr F F E p).coeff (m, l) = _
  rw [AddMonoidAlgebra.coeff_domCongr]

private theorem flatPolynomialToNested_coeff_ne_zero (p : P) (m : σ →₀ ℕ) :
    (flatPolynomialToNested p : N).coeff m ≠ 0 ↔ ∃ l : τ →₀ ℕ, p.coeff ((E).symm (m, l)) ≠ 0 := by
  unfold flatPolynomialToNested
  simp only [RingHom.comp_apply, coeff_map]
  rw [map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C₀ C₁)]
  constructor
  · intro hm
    obtain ⟨l, hl⟩ := support_nonempty.mpr hm
    exact ⟨l, (sumAlgEquiv_coeff_pair p m l) ▸ mem_support_iff.mp hl⟩
  · rintro ⟨l, hl⟩ hzero
    change ((sumAlgEquiv F σ τ p).coeff m) = 0 at hzero
    rw [← sumAlgEquiv_coeff_pair p m l, hzero] at hl
    simp at hl

/-- Currying the zero-cost variables preserves the polynomial Gauss value. -/
theorem weightedGauss_flatPolynomialToNested (w : (σ →₀ ℕ) →+ ℝ) (p : P) :
    weightedGauss zeroConstantValuation w (flatPolynomialToNested p : N) =
      weightedGauss zeroConstantValuation (extendCoefficientCost w) p := by
  let q : N := flatPolynomialToNested p
  have hterm (m : σ →₀ ℕ) (l : τ →₀ ℕ) (hml : p.coeff ((E).symm (m, l)) ≠ 0) :
      weightedTerm zeroConstantValuation w q m =
        weightedTerm zeroConstantValuation (extendCoefficientCost w) p ((E).symm (m, l)) := by
    have hq := (flatPolynomialToNested_coeff_ne_zero p m).mpr ⟨l, hml⟩
    rw [weightedTerm, weightedTerm, zeroConstantValuation_of_ne hq, zeroConstantValuation_of_ne hml,
      zero_add, zero_add]
    change (↑(w m) : WithTop ℝ) = ↑(w (E ((E).symm (m, l))).1)
    rw [AddEquiv.apply_symm_apply]
  apply le_antisymm
  · simp only [weightedGauss]
    rw [Finset.le_inf_iff]
    intro d hd
    let m := (E d).1
    let l := (E d).2
    have he : (E).symm (m, l) = d := (E).symm_apply_apply d
    have hn : p.coeff ((E).symm (m, l)) ≠ 0 := he.symm ▸ mem_support_iff.mp hd
    rw [← he, ← hterm m l hn]
    exact weightedGauss_le_term _ _ _ _
  · simp only [weightedGauss]
    rw [Finset.le_inf_iff]
    intro m hm
    obtain ⟨l, hl⟩ := (flatPolynomialToNested_coeff_ne_zero p m).mp (mem_support_iff.mp hm)
    rw [hterm m l hl]
    exact weightedGauss_le_term _ _ _ _

variable [Fintype σ] [Fintype τ]

/-- The rational extension of currying preserves the weighted Gauss valuation. -/
theorem weightedGaussFrac_flatToNested (w : (σ →₀ ℕ) →+ ℝ) (x : RF) :
    weightedGaussFrac zeroConstantValuation w (flatToNested x : NF) =
      weightedGaussFrac zeroConstantValuation (extendCoefficientCost w) x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective P x
  simp only [div_eq_mul_inv, map_mul, map_inv₀, flatToNested_algebraMap, AddValuation.map_mul,
    AddValuation.map_inv, weightedGaussFrac_algebraMap, weightedGauss_flatPolynomialToNested]

end Counting.GaussSeries
