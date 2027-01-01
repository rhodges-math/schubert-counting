module

public import SchubertCounting.Paper.CountingGaussTransferNestedValue

/-! # Coefficient and mixer weights on nested ordinary rational fields -/

@[expose] public section

namespace Counting.GaussSeries

open MvPolynomial Finset

variable {F σ τ : Type*} [Field F]
local notation "FlatPolynomials" => MvPolynomial (σ ⊕ τ) F
local notation "CoefficientPolynomials" => MvPolynomial τ F
local notation "CoefficientField" => FractionRing CoefficientPolynomials
local notation "NestedPolynomials" => MvPolynomial σ CoefficientField
local notation "FlatField" => FractionRing FlatPolynomials
local notation "NestedField" => FractionRing NestedPolynomials
local notation "split" => (Finsupp.sumFinsuppAddEquivProdFinsupp :
  (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ))

/-- A flat monomial receives its mixer cost plus its coefficient cost. -/
noncomputable def combineGaussCosts
    (w : (σ →₀ ℕ) →+ ℝ) (v : (τ →₀ ℕ) →+ ℝ) : (σ ⊕ τ →₀ ℕ) →+ ℝ :=
  w.comp ((AddMonoidHom.fst _ _).comp (split).toAddMonoidHom) +
    v.comp ((AddMonoidHom.snd _ _).comp (split).toAddMonoidHom)

private theorem combineGaussCosts_pair (w : (σ →₀ ℕ) →+ ℝ) (v : (τ →₀ ℕ) →+ ℝ)
    (m : σ →₀ ℕ) (l : τ →₀ ℕ) : combineGaussCosts w v ((split).symm (m, l)) = w m + v l := by
  change w (split ((split).symm (m, l))).1 + v (split ((split).symm (m, l))).2 = _
  rw [AddEquiv.apply_symm_apply]

variable [Fintype τ]

/-- Taking coefficient minima first gives the same polynomial Gauss value as
weighting each term in both independent variable families at once. -/
theorem weightedGauss_flatPolyToNested_combine (ν : AddValuation F (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (v : (τ →₀ ℕ) →+ ℝ) (p : FlatPolynomials) :
    weightedGauss (weightedGaussFrac ν v) w (flatPolynomialToNested p : NestedPolynomials) =
      weightedGauss ν (combineGaussCosts w v) p := by
  let Q := (sumAlgEquiv F σ τ) p
  let P : NestedPolynomials := flatPolynomialToNested p
  let νC := weightedGaussFrac ν v
  have hCoeff (m : σ →₀ ℕ) :
      νC (P.coeff m) = weightedGauss ν v (Q.coeff m) := by
    change νC
        ((MvPolynomial.map (algebraMap CoefficientPolynomials CoefficientField) Q).coeff m) = _
    rw [coeff_map, weightedGaussFrac_algebraMap]
  have hPair (m : σ →₀ ℕ) (l : τ →₀ ℕ) : (Q.coeff m).coeff l = p.coeff ((split).symm (m, l)) := by
    change (AddMonoidAlgebra.domCongr F F split p).coeff (m, l) = _
    rw [AddMonoidAlgebra.coeff_domCongr]
  have hTerm (m : σ →₀ ℕ) (l : τ →₀ ℕ) :
      weightedTerm ν v (Q.coeff m) l + (w m : WithTop ℝ) =
        weightedTerm ν (combineGaussCosts w v) p ((split).symm (m, l)) := by
    rw [weightedTerm, weightedTerm, hPair, combineGaussCosts_pair, WithTop.coe_add, add_assoc,
      add_comm (v l : WithTop ℝ) (w m : WithTop ℝ)]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun d _ => ?_
    let m := (split d).1
    let l := (split d).2
    have hd : (split).symm (m, l) = d := (split).symm_apply_apply d
    rw [← hd, ← hTerm]
    calc
      _ ≤ weightedTerm νC w P m := weightedGauss_le_term νC w P m
      _ = weightedGauss ν v (Q.coeff m) + (w m : WithTop ℝ) := by rw [weightedTerm, hCoeff]
      _ ≤ _ := add_le_add (weightedGauss_le_term ν v (Q.coeff m) l) le_rfl
  · refine Finset.le_inf fun m _ => ?_
    rw [weightedTerm, hCoeff]
    calc
      _ ≤ (Q.coeff m).support.inf
          (fun l => weightedTerm ν v (Q.coeff m) l + (w m : WithTop ℝ)) := by
        refine Finset.le_inf fun l _ => ?_
        rw [hTerm]
        exact weightedGauss_le_term _ _ _ _
      _ = _ :=
        (Finset.apply_inf_eq_inf_comp_of_linearOrder (s := (Q.coeff m).support)
          (f := weightedTerm ν v (Q.coeff m)) (fun x => x + (w m : WithTop ℝ))
          (fun _ _ h => add_le_add h le_rfl) (by simp)).symm

variable [Fintype σ]

/-- The coefficient and mixer cost comparison extends to ordinary fractions. -/
theorem weightedGaussFrac_flatToNested_combine (ν : AddValuation F (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (v : (τ →₀ ℕ) →+ ℝ) (x : FlatField) :
    weightedGaussFrac (weightedGaussFrac ν v) w (flatToNested x : NestedField) =
      weightedGaussFrac ν (combineGaussCosts w v) x := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective FlatPolynomials x
  simp only [div_eq_mul_inv, map_mul, map_inv₀, flatToNested_algebraMap, AddValuation.map_mul,
    AddValuation.map_inv, weightedGaussFrac_algebraMap,
        weightedGauss_flatPolyToNested_combine]

/-- The same coefficient and mixer weights are preserved when flattening the
nested ordinary fraction field. -/
theorem weightedGaussFrac_nestedToFlat_combine (ν : AddValuation F (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (v : (τ →₀ ℕ) →+ ℝ) (x : NestedField) :
    weightedGaussFrac ν (combineGaussCosts w v) (nestedToFlat x : FlatField) =
      weightedGaussFrac (weightedGaussFrac ν v) w x := by
  rw [← weightedGaussFrac_flatToNested_combine, flatToNested_nestedToFlat]

end Counting.GaussSeries

