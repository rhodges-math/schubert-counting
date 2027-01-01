module

public import SchubertCounting.Paper.CountingPerturbCenterUnique

/-! # Integrality below a degree under composition

Tools for the first coefficient of negative value. Over a field `K` with an additive valuation
`v`, `IntBelow v d f` says that the Taylor coefficients of `f` of total degree below `d` are
integral ("integral below degree `d`").
* `IntBelow.mul`, `intBelow_prod_pow`: products of series without constant terms;
* `coeff_prod_nonneg`: in a substitution, the term of exponent `e` at a coefficient of degree
  below `k + deg e` is integral.
The rule for the first coefficient of negative value itself is in `CountingPerturbOrderedFirst`.
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] {v : AddValuation K Γ₀}

section Basic

variable {σ : Type*}

variable (v) in
/-- The Taylor coefficients of total degree below `d` are integral. -/
def IntBelow (d : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ μ : σ →₀ ℕ, μ.degree < d → 0 ≤ v (coeff μ f)

/-- Integrality below degree `d` implies integrality below every smaller degree. -/
theorem IntBelow.mono {d d' : ℕ} {f : MvPowerSeries σ K} (h : d' ≤ d) (hf : IntBelow v d f) :
    IntBelow v d' f := fun μ hμ => hf μ (lt_of_lt_of_le hμ h)

/-- Products: orders add and the integral range grows by the orders. -/
theorem IntBelow.mul {k a b : ℕ} {f g : MvPowerSeries σ K} (hfa : OrdGe a f) (hgb : OrdGe b g)
    (hf : IntBelow v (k + a) f) (hg : IntBelow v (k + b) g) : IntBelow v (k + a + b) (f * g) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine AddValuation.map_le_sum v fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : p.1.degree < a
  · rw [hfa _ h1, zero_mul, AddValuation.map_zero]; exact le_top
  by_cases h2 : p.2.degree < b
  · rw [hgb _ h2, mul_zero, AddValuation.map_zero]; exact le_top
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
  rw [AddValuation.map_mul]
  exact add_nonneg (hf _ (by omega)) (hg _ (by omega))

/-- The series `1` is integral below every degree. -/
theorem intBelow_one (d : ℕ) : IntBelow v d (1 : MvPowerSeries σ K) := fun μ _ => by
  classical
  rw [coeff_one]; split_ifs <;> simp

/-- Integrality below a degree is preserved by sums. -/
theorem IntBelow.add {d : ℕ} {f g : MvPowerSeries σ K} (hf : IntBelow v d f)
    (hg : IntBelow v d g) : IntBelow v d (f + g) := fun μ hμ => by
  rw [map_add]; exact AddValuation.map_le_add v (hf μ hμ) (hg μ hμ)

/-- Integrality below a degree is preserved by negation. -/
theorem IntBelow.neg {d : ℕ} {f : MvPowerSeries σ K} (hf : IntBelow v d f) :
    IntBelow v d (-f) := fun μ hμ => by rw [map_neg, AddValuation.map_neg]; exact hf μ hμ

/-- A product of powers of series without constant term, integral below degree `k + 1`, is
integral below degree `k + N`, `N` the total exponent. -/
theorem intBelow_prod_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) {k : ℕ}
    {G : ι → MvPowerSeries σ K} (h1 : ∀ i, OrdGe 1 (G i)) (hG : ∀ i, IntBelow v (k + 1) (G i)) :
    IntBelow v (k + ∑ i ∈ s, e i) (∏ i ∈ s, G i ^ e i) := by
  classical
  have hpow : ∀ i m, IntBelow v (k + m) (G i ^ m) := by
    intro i m
    induction m with
    | zero => simpa using intBelow_one k
    | succ m ih =>
      rw [pow_succ, ← add_assoc]
      exact IntBelow.mul ((h1 i).pow m |>.mono (by simp)) (h1 i) ih (hG i)
  induction s using Finset.induction_on with
  | empty => simpa using intBelow_one k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := IntBelow.mul (((h1 i).pow (e i)).mono (by simp)) (ordGe_prod_pow s e h1)
      (hpow i (e i)) ih
    exact h.mono (by omega)

end Basic

section Subst

variable {σ τ : Type*} [Finite σ]

/-- Each term of the substitution formula. -/
theorem coeff_subst_eq_finsum {G : σ → MvPowerSeries τ K} (hG : ∀ j, OrdGe 1 (G j))
    (f : MvPowerSeries σ K) (μ : τ →₀ ℕ) :
    coeff μ (f.subst G) = ∑ᶠ e, coeff e f • coeff μ (e.prod fun s n => G s ^ n) :=
  coeff_subst (hasSubst_of_constantCoeff_zero fun j => ordGe_one_iff.mp (hG j)) f μ

/-- A finite sum of integral terms is integral. -/
theorem val_finsum_nonneg {α : Type*} {f : α → K} (hf : ∀ a, 0 ≤ v (f a)) :
    0 ≤ v (∑ᶠ a, f a) := by
  classical
  by_cases hfin : (Function.support f).Finite
  · rw [finsum_eq_sum f hfin]
    exact AddValuation.map_le_sum v fun a _ => hf a
  · rw [finsum_of_infinite_support hfin, AddValuation.map_zero]; exact le_top

variable {G : σ → MvPowerSeries τ K} {k : ℕ}

omit [Finite σ] in
/-- The term of exponent `e` of a substitution at a coefficient of degree below
`k + deg e` is integral. -/
theorem coeff_prod_nonneg (h1 : ∀ j, OrdGe 1 (G j)) (hG : ∀ j, IntBelow v (k + 1) (G j))
    (e : σ →₀ ℕ) {μ : τ →₀ ℕ} (hμ : μ.degree < k + e.degree) :
    0 ≤ v (coeff μ (e.prod fun s n => G s ^ n)) := by
  have := intBelow_prod_pow (v := v) e.support (fun i => e i) h1 hG
  rw [← Finsupp.degree_apply] at this
  exact this μ hμ

end Subst

end Counting
