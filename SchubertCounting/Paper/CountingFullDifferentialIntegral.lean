module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import SchubertCounting.Paper.CountingFullDifferentialLogSquare
public import SchubertCounting.Paper.CountingValueLatticeField
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.WithTopology

/-! # Integrality of logarithmic derivatives in independently valued coordinates -/

@[expose] public section

namespace Counting.FullDifferential

open MvPolynomial

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem derivation_mul_bound (ν : AddValuation K (WithTop Γ)) (D : Derivation k K K)
    {x y : K} (hx : ν x ≤ ν (D x)) (hy : ν y ≤ ν (D y)) : ν (x * y) ≤ ν (D (x * y)) := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine le_trans (le_min ?_ ?_) (ν.map_add _ _)
  · rw [ν.map_mul, ν.map_mul]
    exact add_le_add le_rfl hy
  · rw [ν.map_mul, ν.map_mul, add_comm (ν x) (ν y)]
    exact add_le_add le_rfl hx

private theorem derivation_prod_bound (ν : AddValuation K (WithTop Γ)) (D : Derivation k K K)
    {ι : Type*} (s : Finset ι) (t : ι → K) (h : ∀ i ∈ s, ν (t i) ≤ ν (D (t i))) :
    ν (∏ i ∈ s, t i) ≤ ν (D (∏ i ∈ s, t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact derivation_mul_bound ν D (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem derivation_pow_bound (ν : AddValuation K (WithTop Γ)) (D : Derivation k K K)
    {x : K} (h : ν x ≤ ν (D x)) (a : ℕ) : ν (x ^ a) ≤ ν (D (x ^ a)) := by
  induction a with
  | zero => simp [D.map_one_eq_zero]
  | succ a ih => rw [pow_succ]; exact derivation_mul_bound ν D ih h

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]

private theorem monomial_term_value (ν : AddValuation K (WithTop Γ))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {x : ι → K} (hx : ∀ i, x i ≠ 0) {c : k} (hc : c ≠ 0) (a : ι →₀ ℕ) :
    ν (algebraMap k K c * ∏ i, x i ^ a i) = ↑(∑ i, a i • val0 ν (x i)) := by
  rw [ν.map_mul, hConst c hc, zero_add]
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ν.map_mul, ν.map_pow,
        ← coe_val0 ν (hx i), ← WithTop.coe_nsmul, ih, WithTop.coe_add]

/-- A derivation bounded on independent generators is bounded on their nonzero
polynomial evaluations, since each has a unique least monomial. -/
theorem derivation_aeval_bound (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (D : Derivation k K K)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {x : ι → K} (hx : ∀ i, x i ≠ 0) (hi : LinearIndependent ℚ (fun i => ψ (val0 ν (x i))))
    (hD : ∀ i, ν (x i) ≤ ν (D (x i))) {P : MvPolynomial ι k} (hP : P ≠ 0) :
    ν (aeval x P) ≤ ν (D (aeval x P)) := by
  obtain ⟨a, _, hn, ha, hMin⟩ := exists_aeval_monomial_value ν ψ hConst hx hi hP
  have hEval : aeval x P = ∑ m ∈ P.support, algebraMap k K (P.coeff m) * ∏ i, x i ^ m i := by
    rw [aeval_def, eval₂_eq']
  have h₀ : ν (aeval x P) = (↑(∑ i, a i • val0 ν (x i)) : WithTop Γ) :=
    (coe_val0 ν hn).symm.trans (congrArg ((↑) : Γ → WithTop Γ) ha)
  conv_rhs => rw [hEval, map_sum]
  apply ν.map_le_sum
  intro m hm
  refine le_trans ?_ (derivation_mul_bound ν D ?_ ?_)
  · rw [h₀, monomial_term_value ν hConst hx (mem_support_iff.mp hm)]
    by_cases he : m = a
    · rw [he]
    · exact WithTop.coe_le_coe.mpr (hMin m hm he).le
  · rw [D.map_algebraMap, ν.map_zero]
    exact le_top
  · exact derivation_prod_bound ν D _ _ fun i _ => derivation_pow_bound ν D (hD i) _

/-- In independently valued generators, a logarithmic derivative bounded on those
generators is integral on every element of their rational function field. -/
theorem logDerivative_integral_adjoin (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (D : Derivation k K K)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {x : ι → K} (hx : ∀ i, x i ≠ 0) (hi : LinearIndependent ℚ (fun i => ψ (val0 ν (x i))))
    (hD : ∀ i, ν (x i) ≤ ν (D (x i)))
    {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range x)) :
    logDerivative D y ∈ ν.toValuation.valuationSubring := by
  by_cases h : y = 0
  · rw [h]
    simp [logDerivative]
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff k x y).mp hy
  have hp : aeval x P ≠ 0 := fun h' => h (by simp [hPQ, h'])
  have hq : aeval x Q ≠ 0 := fun h' => h (by simp [hPQ, h'])
  have hpol {P : MvPolynomial ι k} (hP : aeval x P ≠ 0) :
      logDerivative D (aeval x P) ∈ ν.toValuation.valuationSubring := by
    have hp₀ : P ≠ 0 := fun h₀ => hP (by simp [h₀])
    have hB := derivation_aeval_bound ν ψ D hConst hx hi hD hp₀
    change ν.toValuation ((aeval x P)⁻¹ * D (aeval x P)) ≤ 1
    rw [← div_eq_inv_mul, Valuation.map_div]
    exact (div_le_one₀ ((ν.toValuation.ne_zero_iff.mpr hP).pos)).mpr hB
  rw [hPQ, div_eq_mul_inv, logDerivative_mul D hp (inv_ne_zero hq), logDerivative_inv D hq]
  exact add_mem (hpol hp) (neg_mem (hpol hq))

end Counting.FullDifferential
