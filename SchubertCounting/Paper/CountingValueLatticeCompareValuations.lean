module

public import SchubertCounting.Paper.CountingResidueLabelExponent

/-! # Comparison of valuations on rational generators -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {k K E Γ : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

/-- Over different valued fields with the same value group, independent coordinate values and
trivial coefficient valuations give the same polynomial values. -/
theorem aeval_eq_of_equal_independent_values {ι : Type} [Fintype ι]
    (ν : AddValuation K (WithTop Γ)) (μ : AddValuation E (WithTop Γ))
    (r : ι → K) (s : ι → E) (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (hν : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hμ : ∀ c : k, c ≠ 0 → μ (algebraMap k E c) = 0)
    (hInd : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (hEq : ∀ i, val0 μ (s i) = val0 ν (r i))
    (P : MvPolynomial ι k) :
    ν (aeval r P) = μ (aeval s P) := by
  by_cases hp : P = 0
  · rw [hp, map_zero (aeval r), map_zero (aeval s), ν.map_zero, μ.map_zero]
  have hI : LinearIndependent ℚ (fun i => val0 μ (s i)) := (funext hEq).symm ▸ hInd
  obtain ⟨m, hm, hrP, hvr, hmin⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ) hν hr hInd hp
  obtain ⟨m', hm', hsP, hvs, hmin'⟩ := exists_aeval_monomial_value μ (AddMonoidHom.id Γ) hμ hs hI hp
  have he : m = m' := by
    by_contra hn
    have hlt := hmin m' hm' (Ne.symm hn)
    have hgt := hmin' m hm hn
    simp only [hEq] at hgt
    exact lt_asymm hlt hgt
  rw [← coe_val0 ν hrP, ← coe_val0 μ hsP, hvr, hvs, he]
  simp only [hEq]

/-- Values on an independent generating tuple determine an extension of the trivial
valuation on the coefficient field. -/
theorem addValuation_eq_of_eq_on_generators {ι : Type} [Fintype ι]
    (ν μ : AddValuation E (WithTop Γ)) (x : ι → E) (hx : ∀ i, x i ≠ 0)
    (hν : ∀ c : k, c ≠ 0 → ν (algebraMap k E c) = 0)
    (hμ : ∀ c : k, c ≠ 0 → μ (algebraMap k E c) = 0)
    (hI : LinearIndependent ℚ (fun i => val0 ν (x i)))
    (hEq : ∀ i, val0 μ (x i) = val0 ν (x i))
    (hGen : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ν = μ := by
  ext y
  have hy : y ∈ IntermediateField.adjoin k (Set.range x) := by
    rw [hGen]
    exact IntermediateField.mem_top
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k x y).mp hy
  have hVal := aeval_eq_of_equal_independent_values ν μ x x hx hx hν hμ hI hEq
  rw [ν.map_div, μ.map_div, hVal p, hVal q]

end Counting
