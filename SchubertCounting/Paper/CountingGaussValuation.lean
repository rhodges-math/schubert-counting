module

public import SchubertCounting.Paper.CountingCentralGaussOre
public import SchubertCounting.Paper.CountingTensorGaussCost

/-! # The Gauss valuation over a valued division ring

Definition 5.2 and Lemma 5.4. `D` is a division ring with a valuation
`ν : D → Γ ∪ {+∞}` into a totally ordered abelian group `Γ`; `z_i` (`i ∈ σ`, `σ` finite) are
commuting indeterminates, each commuting with every element of `D`; `γ ∈ Γ^σ`.

* `gaussWeight γ`: the weight `α ↦ α · γ = ∑ α_i γ_i` of an exponent vector; it equals
  `GaussSeries.gaussCosts γ` (`gaussWeight_eq_gaussCosts`).
* `gaussValuation`: **Definition 5.2**, the least `ν(c_α) + α · γ` over the nonzero
  coefficients `c_α` (`gaussValuation_eq_inf'`, (5.3)), with `ν(0) = +∞` and `ν(z_i) = γ_i`.
* `gauss_valuation`: **Lemma 5.4**, (i) `ν(fg) = ν(f) + ν(g)`; (ii) `D[z]` embeds in the
  division ring of right fractions `Frac D σ`, every element is `a b⁻¹`, and `ν` extends to it
  uniquely, with `ν(ab⁻¹) = ν(a) - ν(b)`.
-/

@[expose] public section

namespace Counting.CentralMultivar

open scoped nonZeroDivisors

noncomputable section

variable {D Γ σ : Type*} [DivisionRing D] [AddCommGroup Γ]

/-- The weight `α · γ = ∑ α_i γ_i` of an exponent vector `α`. -/
def gaussWeight (γ : σ → Γ) : (σ →₀ ℕ) →+ Γ :=
  Finsupp.liftAddHom fun i => multiplesHom Γ (γ i)

/-- The weight of `α` is `∑_i α_i γ_i`. -/
theorem gaussWeight_apply (γ : σ → Γ) (α : σ →₀ ℕ) :
    gaussWeight γ α = α.sum fun i m => m • γ i := by
  rw [gaussWeight, Finsupp.liftAddHom_apply]
  rfl

/-- The weight of `z_i^m` is `m γ_i`. -/
@[simp] theorem gaussWeight_single (γ : σ → Γ) (i : σ) (m : ℕ) :
    gaussWeight γ (Finsupp.single i m) = m • γ i := by
  rw [gaussWeight, Finsupp.liftAddHom_apply_single]
  rfl

/-- The indeterminate `z_i` of `D[z]`. -/
def gaussVar (i : σ) : Polys D σ := AddMonoidAlgebra.single (Finsupp.single i 1) 1

/-- The constant polynomial `c ∈ D`. -/
def gaussConst (c : D) : Polys D σ := AddMonoidAlgebra.single 0 c

/-- Each indeterminate commutes with every element of `D`. -/
theorem gaussVar_commute_const (i : σ) (c : D) :
    Commute (gaussVar i : Polys D σ) (gaussConst c) := by
  simp only [Commute, SemiconjBy, gaussVar, gaussConst, AddMonoidAlgebra.single_mul_single,
    add_zero, zero_add, one_mul, mul_one]

/-- The indeterminates commute with each other. -/
theorem gaussVar_commute (i j : σ) : Commute (gaussVar i : Polys D σ) (gaussVar j) := by
  simp only [Commute, SemiconjBy, gaussVar, AddMonoidAlgebra.single_mul_single, mul_one,
    add_comm (Finsupp.single i 1) (Finsupp.single j 1)]

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ] (ν : AddValuation D (WithTop Γ)) (γ : σ → Γ)

/-- **Definition 5.2 (Gauss valuation).** The extension of `ν` to `D[z]` associated to
`γ`: the least value `ν(c_α) + α · γ` over the nonzero coefficients. -/
def gaussValuation (f : Polys D σ) : WithTop Γ := weightedGauss ν (gaussWeight γ) f

/-- `ν(0) = +∞`. -/
@[simp] theorem gaussValuation_zero : gaussValuation ν γ (0 : Polys D σ) = ⊤ :=
  weightedGauss_zero ν _

/-- **(5.3).** For a nonzero polynomial `f = ∑ c_α z^α`,
`ν(f) = min_{c_α ≠ 0} {ν(c_α) + α · γ}`. -/
theorem gaussValuation_eq_inf' {f : Polys D σ} (hf : f ≠ 0) :
    gaussValuation ν γ f = f.coeff.support.inf'
      (Finsupp.support_nonempty_iff.mpr fun h => hf (AddMonoidAlgebra.ext h))
      (fun α => ν (f.coeff α) + ((α.sum fun i m => m • γ i : Γ) : WithTop Γ)) := by
  rw [gaussValuation, weightedGauss, ← Finset.inf'_eq_inf (Finsupp.support_nonempty_iff.mpr
    fun h => hf (AddMonoidAlgebra.ext h))]
  refine Finset.inf'_congr _ rfl fun α _ => ?_
  rw [weightedTerm, gaussWeight_apply]

/-- A single term `c z^α` has value `ν(c) + α · γ`. -/
theorem gaussValuation_single (α : σ →₀ ℕ) (c : D) :
    gaussValuation ν γ (AddMonoidAlgebra.single α c) = ν c + (gaussWeight γ α : WithTop Γ) := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  rw [gaussValuation, weightedGauss, AddMonoidAlgebra.coeff_single,
    Finsupp.support_single _ hc, Finset.inf_singleton, weightedTerm,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- `ν(z_i) = γ_i`. -/
theorem gaussValuation_var (i : σ) : gaussValuation ν γ (gaussVar i : Polys D σ) = γ i := by
  rw [gaussVar, gaussValuation_single, ν.map_one, zero_add, gaussWeight_single, one_nsmul]

/-- The Gauss valuation restricts to `ν` on the constants. -/
theorem gaussValuation_const (c : D) : gaussValuation ν γ (gaussConst c : Polys D σ) = ν c := by
  rw [gaussConst, gaussValuation_single, map_zero, WithTop.coe_zero, add_zero]

omit [DivisionRing D] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
/-- The exponent weight is the weight `gaussCosts γ` used by the consistency tests. -/
theorem gaussWeight_eq_gaussCosts (γ : σ → Γ) : gaussWeight γ = GaussSeries.gaussCosts γ := by
  classical
  apply Finsupp.addHom_ext
  intro i m
  rw [gaussWeight_single, GaussSeries.gaussCosts_single]

variable [Fintype σ]

/-- **Lemma 5.4.** (i) `ν(fg) = ν(f) + ν(g)` on `D[z]`. (ii) `D[z]` embeds in the division ring
of right fractions `Frac D σ`, whose every element is `a b⁻¹` with `b ≠ 0`; the Gauss valuation
extends to a valuation on it, uniquely, and `ν(ab⁻¹) = ν(a) - ν(b)`. -/
theorem gauss_valuation :
    (∀ f g : Polys D σ, gaussValuation ν γ (f * g) = gaussValuation ν γ f + gaussValuation ν γ g) ∧
      Function.Injective (ofPoly : Polys D σ → Frac D σ) ∧
      (∀ x : Frac D σ, ∃ a b : Polys D σ, b ≠ 0 ∧ x = ofPoly a * (ofPoly b)⁻¹) ∧
      (∃! μ : AddValuation (Frac D σ) (WithTop Γ),
        ∀ f : Polys D σ, μ (ofPoly f) = gaussValuation ν γ f) ∧
      ∀ a b : Polys D σ, b ≠ 0 →
        weightedGaussFrac ν (gaussWeight γ) (ofPoly a * (ofPoly b)⁻¹) =
          gaussValuation ν γ a - gaussValuation ν γ b := by
  refine ⟨weightedGauss_multiplicative ν _, ofPoly_injective, fun x => ?_, ?_,
    fun a b _ => weightedGaussFrac_right_div ν _ a b⟩
  · obtain ⟨a, b, hb, hx, -⟩ := weightedGauss_rightFractions ν (gaussWeight γ) x
    exact ⟨a, b, hb, hx⟩
  · refine ⟨weightedGaussFrac ν (gaussWeight γ), weightedGaussFrac_ofPoly ν _, ?_⟩
    intro μ hμ
    ext x
    obtain ⟨a, b, -, hx, -⟩ := weightedGauss_rightFractions ν (gaussWeight γ) x
    rw [hx, μ.map_mul, μ.map_inv, AddValuation.map_mul, AddValuation.map_inv, hμ, hμ,
      weightedGaussFrac_ofPoly, weightedGaussFrac_ofPoly]
    rfl

end
end Counting.CentralMultivar
