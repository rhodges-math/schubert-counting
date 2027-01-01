module

public import SchubertCounting.Paper.CountingRealHensel

/-!
# Newton lifting for polynomials with bounded coefficients

A polynomial whose coefficients are integral can be read over the
unit-ball subring. This preserves its evaluations and Jacobian over the
original field.
-/

@[expose] public section

namespace Counting.RealHensel

open Matrix MvPolynomial

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K]

/-- Read a polynomial with integral coefficients over the unit-ball subring. -/
noncomputable def integralPolynomial (P : MvPolynomial σ K) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    MvPolynomial σ (integers K) :=
  ∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩

/-- Mapping the integral polynomial back to `K` recovers `P`. -/
@[simp] theorem map_integralPolynomial (P : MvPolynomial σ K) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    MvPolynomial.map (integers K).subtype (integralPolynomial P hP) = P := by
  simp only [integralPolynomial, map_sum, MvPolynomial.map_monomial, Subring.subtype_apply]
  exact (MvPolynomial.as_sum P).symm

variable [Fintype σ] [DecidableEq σ] [CompleteSpace K]

/-- Multivariate Hensel lifting over a complete nonarchimedean normed field.
The root is unique among the tuples with each coordinate in the residue class
of the given point. -/
theorem existsUnique_zero_near (F : σ → MvPolynomial σ K) (z : σ → K)
    (hCoeff : ∀ i m, ‖(F i).coeff m‖ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hResidual : ∀ i, ‖eval z (F i)‖ < 1) (hJ : ‖(SeriesFields.jacobianAt F z).det‖ = 1) :
    ∃! x : σ → K, (∀ i, ‖x i - z i‖ < 1) ∧ ∀ i, eval x (F i) = 0 := by
  let G := fun i => integralPolynomial (F i) (hCoeff i)
  let z₀ : σ → integers K := fun i => ⟨z i, hz i⟩
  have hG (i : σ) : MvPolynomial.map (integers K).subtype (G i) = F i :=
    map_integralPolynomial (F i) (hCoeff i)
  have hEval (x : σ → K) (i : σ) : evalSystem G x i = eval x (F i) := by
    change eval₂ (integers K).subtype x (G i) = _
    rw [← MvPolynomial.eval_map, hG]
  have hJac : fieldJacobian G z₀ = SeriesFields.jacobianAt F z := by
    apply Matrix.ext
    intro i j
    change (integers K).subtype (eval z₀ (pderiv j (G i))) = eval z (pderiv j (F i))
    rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map, hG]
    rfl
  have hZero (x : σ → K) : evalSystem G x = 0 ↔ ∀ i, eval x (F i) = 0 := by
    constructor
    · intro h i
      rw [← hEval]
      exact congrFun h i
    · intro h
      funext i
      exact (hEval x i).trans (h i)
  have h := existsUnique_integralSystem_zero_near G z₀
    (fun i => by rw [hEval]; exact hResidual i) (by rwa [hJac])
  simpa only [hZero] using h

end Counting.RealHensel
