module

public import SchubertCounting.Paper.CountingResidueMonomial

/-! # Evaluating and reducing scaled incidence equations -/

@[expose] public section

namespace Counting

open IsLocalRing MvPolynomial

variable {k K σ Γ₀ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- The coefficient formula for a normalized polynomial evaluates to the scaled original
evaluation divided by the evaluation at the scaling tuple. -/
theorem eval_residueNormalized (v : Valuation K Γ₀) (r : σ → K) (P : MvPolynomial σ k)
    (Q : MvPolynomial σ v.valuationSubring)
    (hQ : Q.map (algebraMap v.valuationSubring K) =
      ∑ i ∈ P.support, monomial i (residueScaledCoeff r P i / aeval r P))
    (x : σ → K) :
    aeval x Q = aeval (fun i => r i * x i) P / aeval r P := by
  classical
  rw [aeval_def, eval₂_eq_eval_map, hQ, map_sum]
  conv_rhs => rw [aeval_def, MvPolynomial.eval₂_eq', div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, residueScaledCoeff, aeval_monomial]
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_pow, Finset.prod_mul_distrib]
  ring

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

/-- Normalizing a nonzero polynomial along independently valued coordinates gives the
scaled evaluation and a single residual monomial. -/
theorem exists_residueNormalized (ν : AddValuation K (WithTop Γ)) (r : σ → K)
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ m ∈ P.support, aeval r P ≠ 0 ∧
      (∀ i ∈ P.support, i ≠ m → ν (residueScaledCoeff r P m) < ν (residueScaledCoeff r P i)) ∧
      ∃ Q : MvPolynomial σ ν.toValuation.valuationSubring,
        (∀ x : σ → K, aeval x Q = aeval (fun i => r i * x i) P / aeval r P) ∧
        Q.map (residue ν.toValuation.valuationSubring) = monomial m 1 := by
  obtain ⟨m, hm, hmin, hEval, Q, hQ, hRed⟩ :=
    monomial_reduction_independent ν r P hP hr hConst hW
  exact ⟨m, hm, hEval, hmin, Q, eval_residueNormalized ν.toValuation r P Q hQ, hRed⟩

variable {ι : Type*} [Fintype ι]

/-- In the normalized incidence equation, only the summand with unit ratio survives
reduction. The polynomial still evaluates to the original scaled incidence equation. -/
theorem exists_normalized_cramer_equation (ν : AddValuation K (WithTop Γ)) (r : σ → K)
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (D : MvPolynomial σ k) (hD : D ≠ 0) (N : ι → MvPolynomial σ k)
    (c : ι → K) (a : ι) (ha : N a ≠ 0)
    (hIntegral : ∀ i, 0 ≤ ν (c i * aeval r (N i) / aeval r D))
    (hUnit : ν (c a * aeval r (N a) / aeval r D) = 0)
    (hSmall : ∀ i, i ≠ a → 0 < ν (c i * aeval r (N i) / aeval r D)) :
    let O := ν.toValuation.valuationSubring
    ∃ d ∈ D.support, ∃ m ∈ (N a).support,
    (∀ j ∈ D.support, j ≠ d → ν (residueScaledCoeff r D d) < ν (residueScaledCoeff r D j)) ∧
    (∀ j ∈ (N a).support, j ≠ m →
      ν (residueScaledCoeff r (N a) m) < ν (residueScaledCoeff r (N a) j)) ∧
    ∃ u : (ResidueField O)ˣ, ∃ E : MvPolynomial σ O,
      (∀ x : σ → K, aeval x E =
        (aeval (fun j => r j * x j) D - ∑ i, c i * aeval (fun j => r j * x j) (N i)) /
          aeval r D) ∧
      E.map (residue O) = monomial d 1 - monomial m (u : ResidueField O) := by
  classical
  let v := ν.toValuation
  let O := v.valuationSubring
  let t (i) : O := ⟨c i * aeval r (N i) / aeval r D, hIntegral i⟩
  obtain ⟨d, hd, -, hDmin, E₀, hE₀, hE₀Red⟩ := exists_residueNormalized ν r hr hConst hW D hD
  have hForm (i : ι) : ∃ (m : σ →₀ ℕ) (E : MvPolynomial σ O),
      (∀ x : σ → K, aeval x (MvPolynomial.C (t i) * E) =
        c i * aeval (fun j => r j * x j) (N i) / aeval r D) ∧
      (N i ≠ 0 → m ∈ (N i).support ∧
        (∀ j ∈ (N i).support, j ≠ m →
          ν (residueScaledCoeff r (N i) m) < ν (residueScaledCoeff r (N i) j)) ∧
        E.map (residue O) = monomial m 1) := by
    by_cases hi : N i = 0
    · exact ⟨0, 0, by simp [hi], fun h => (h hi).elim⟩
    obtain ⟨m, hm, hNz, hmin, Q, hEval, hRed⟩ := exists_residueNormalized ν r hr hConst hW (N i) hi
    refine ⟨m, Q, ?_, fun _ => ⟨hm, hmin, hRed⟩⟩
    intro x
    rw [map_mul, aeval_C, hEval]
    change c i * aeval r (N i) / aeval r D *
      (aeval (fun j => r j * x j) (N i) / aeval r (N i)) =
        c i * aeval (fun j => r j * x j) (N i) / aeval r D
    field_simp [hNz]
  choose m Q hEval hRed using hForm
  have hNonzero : residue O (t a) ≠ 0 := by
    rw [ne_eq, residue_eq_zero_iff, v.mem_maximalIdeal_iff]
    change ¬ 0 < ν (c a * aeval r (N a) / aeval r D)
    simp [hUnit]
  let u := Units.mk0 (residue O (t a)) hNonzero
  let E := E₀ - ∑ i, MvPolynomial.C (t i) * Q i
  refine ⟨d, hd, m a, (hRed a ha).1, hDmin, (hRed a ha).2.1, u, E, ?_, ?_⟩
  · intro x
    change aeval x (E₀ - ∑ i, MvPolynomial.C (t i) * Q i) = _
    rw [map_sub, map_sum, hE₀, sub_div]
    simp only [hEval, div_eq_mul_inv, Finset.sum_mul]
  · change (E₀ - ∑ i, MvPolynomial.C (t i) * Q i).map (residue O) = _
    rw [map_sub, hE₀Red, map_sum, Finset.sum_eq_single a]
    · rw [map_mul, map_C, (hRed a ha).2.2, C_mul_monomial, mul_one]
      rfl
    · intro i _ hi
      have hzero : residue O (t i) = 0 := by
        rw [residue_eq_zero_iff, v.mem_maximalIdeal_iff]
        exact hSmall i hi
      rw [map_mul, map_C, hzero, map_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- A polynomial whose reduction is a monomial of coefficient one evaluates to a
unit at any tuple of units. -/
theorem eval_isUnit_of_monomial_reduction {R τ : Type*} [CommRing R] [IsLocalRing R]
    (Q : MvPolynomial τ R) (m : τ →₀ ℕ) (hQ : Q.map (residue R) = monomial m 1)
    (x : τ → Rˣ) : IsUnit (eval (fun i => (x i : R)) Q) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [MvPolynomial.map_eval, hQ, eval_monomial, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).mpr (x i).isUnit)

end Counting
