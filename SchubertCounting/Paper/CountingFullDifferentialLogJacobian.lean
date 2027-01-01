module

public import SchubertCounting.Paper.CountingFullDifferentialLogSquare
public import SchubertCounting.Paper.CountingValueLatticeField

/-! # Logarithmic Jacobian changes between rational coordinate systems -/

@[expose] public section

namespace Counting.FullDifferential

open Matrix MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {ι ρ τ : Type*}

private theorem derivation_aeval_eq_of_generator_eq {D E : Derivation k K K}
    {x : ι → K} (h : ∀ i, D (x i) = E (x i)) (P : MvPolynomial ι k) :
    D (aeval x P) = E (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [D.map_algebraMap, E.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Derivation.leibniz, hp, h i]

/-- Derivations agreeing on generators of an intermediate field agree on that field. -/
theorem derivation_eq_at_adjoin {D E : Derivation k K K} {x : ι → K}
    (h : ∀ i, D (x i) = E (x i))
    {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range x)) : D y = E y := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k x y).mp hy
  rw [D.leibniz_div, E.leibniz_div, derivation_aeval_eq_of_generator_eq h P,
    derivation_aeval_eq_of_generator_eq h Q]

/-- The logarithmic Jacobian, with one row for each displayed scalar and one column
for each Euler coordinate derivation. -/
def logJacobian (D : τ → Derivation k K K) (p : ρ → K) : Matrix ρ τ K :=
  fun i j => logDerivative (D j) (p i)

variable [Fintype ι] [DecidableEq ι]

private theorem derivation_euler_on_adjoin {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (D : ι → Derivation k K K) (hD : ∀ i j, D j (x i) = if i = j then x i else 0)
    (E : Derivation k K K) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range x)) :
    E y = ∑ i, logDerivative E (x i) * D i y := by
  let E' := ∑ i, logDerivative E (x i) • D i
  have hEval (a : K) : E' a = ∑ i, logDerivative E (x i) * D i a := by
    change ((↑E' : K →ₗ[k] K) a) = _
    dsimp only [E']
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have he (j) : E (x j) = E' (x j) := by
    rw [hEval, Finset.sum_eq_single j]
    · rw [hD, ite_eq_left rfl, logDerivative, smul_eq_mul]
      rw [mul_assoc, mul_comm (E (x j)) (x j), ← mul_assoc, inv_mul_cancel₀ (hx j), one_mul]
    · intro i _ hij
      rw [hD, ite_eq_right hij.symm, mul_zero]
    · simp
  rw [derivation_eq_at_adjoin he hy, hEval]

/-- On an independently generated rational coordinate field the logarithmic
Jacobians obey the multiplicative chain rule. -/
theorem logJacobian_chain {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (D : ι → Derivation k K K) (hD : ∀ i j, D j (x i) = if i = j then x i else 0)
    (E : τ → Derivation k K K) (y : ρ → K)
    (hy : ∀ i, y i ∈ IntermediateField.adjoin k (Set.range x)) :
    logJacobian E y = logJacobian D y * logJacobian E x := by
  ext i j
  change (y i)⁻¹ * E j (y i) = ∑ l, ((y i)⁻¹ * D l (y i)) * logDerivative (E j) (x l)
  rw [derivation_euler_on_adjoin hx D hD (E j) (hy i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

omit [Fintype ι] in
/-- Euler derivations give the identity logarithmic Jacobian on their own coordinates. -/
theorem logJacobian_euler {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (D : ι → Derivation k K K) (hD : ∀ i j, D j (x i) = if i = j then x i else 0) :
    logJacobian D x = 1 := by
  ext i j
  change (x i)⁻¹ * D j (x i) = (1 : Matrix ι ι K) i j
  rw [hD, Matrix.one_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, inv_mul_cancel₀ (hx i)]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end Counting.FullDifferential
