module

public import SchubertCounting.SeriesFields.Main

/-!
# Iterated Puiseux series: algebraic closure and Hensel lifting

The field `𝔽 = IterPuiseux b` of iterated Puiseux series over `ℂ` in `s₁, …, s_b` is
algebraically closed, and for a square polynomial system over its valuation ring each residue
solution with invertible Jacobian lifts uniquely to the valuation ring (`puiseux`). The same holds
for rational equations with unit denominators at the residue solution.
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux MvPolynomial

/-- **Iterated Puiseux series.** The field `𝔽` of iterated Puiseux series in `b` variables is
algebraically closed. For a square system of polynomials over its valuation ring, each solution over
the residue field `ℂ` with invertible Jacobian lifts uniquely to a solution in the valuation ring.
-/
theorem puiseux (b : ℕ) :
    IsAlgClosed (IterPuiseux b) ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → MvPolynomial σ (integers b))
        (x₀ : σ → ℂ), (∀ i, eval x₀ ((F i).map (residue b)) = 0) →
        IsUnit (jacobianAt (fun i => (F i).map (residue b)) x₀).det →
        ∃! x : σ → integers b, (∀ i, residue b (x i) = x₀ i) ∧ ∀ i, eval x (F i) = 0 :=
  ⟨inferInstance, fun F x₀ h0 hJ => existsUnique_lift b F x₀ h0 hJ⟩

end Counting
