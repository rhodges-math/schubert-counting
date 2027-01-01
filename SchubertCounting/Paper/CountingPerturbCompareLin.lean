module

public import SchubertCounting.Paper.CountingPerturbCompareComp
public import SchubertCounting.Paper.CountingPerturbOrderedNeg

/-! # The reduced derivatives of the two changes of chart are inverse

The reverse change has the same description starting in the new chart, so the two reduced
derivatives are inverse. The derivative at the center of a formal map
`F : τ → K⟦σ⟧` is the matrix `derivMat F` of its coefficients of degree one; the chain rule
`derivMat_subst` holds for substitutions without constant terms. With `flagChange_comp` in both
directions the two derivatives are inverse (`derivMat_flagChange_inv`); their entries are integral,
so their reductions are inverse as well.
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀}

/-- **The derivative at the center** of a formal map: its coefficients of degree one. -/
noncomputable def derivMat {σ τ : Type*} (F : τ → MvPowerSeries σ K) : Matrix τ σ K :=
  fun i j => coeff (Finsupp.single j 1) (F i)

/-- **The chain rule** for the derivative at the center. -/
theorem derivMat_subst {ρ σ τ : Type*} [Fintype ρ] [DecidableEq ρ] {G : ρ → MvPowerSeries σ K}
    (hG : ∀ k, OrdGe 1 (G k)) (F : τ → MvPowerSeries ρ K) (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (MvPowerSeries.subst G (F i)) =
      ∑ k, coeff (Finsupp.single k 1) (F i) * coeff (Finsupp.single j 1) (G k) := by
  classical
  rw [coeff_subst_eq_finsum hG]
  have hsupp : (Function.support fun e : ρ →₀ ℕ => coeff e (F i) •
      coeff (Finsupp.single j 1) (e.prod fun s n => G s ^ n)) ⊆
        ↑(Finset.univ.image fun k : ρ => Finsupp.single k 1) := by
    intro e he
    simp only [Function.mem_support, ne_eq] at he
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    push Not at hne
    apply he
    by_cases h2 : e.degree < 2
    · rcases eq_zero_or_single_of_degree_lt_two h2 with rfl | ⟨k, rfl⟩
      · simp [coeff_one]
      · exact absurd rfl (hne k)
    · have := ordGe_prod_pow e.support (fun s => e s) hG
      rw [← Finsupp.degree_apply] at this
      rw [Finsupp.prod, this _ (by rw [Finsupp.degree_single]; omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image
    (fun k _ k' _ hk => Finsupp.single_left_injective one_ne_zero hk)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]

/-- **Formal maps inverse to each other have inverse derivatives.** -/
theorem derivMat_mul_eq_one {σ τ : Type*} [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {F : τ → MvPowerSeries σ K} {F' : σ → MvPowerSeries τ K} (hF : ∀ i, OrdGe 1 (F i))
    (hcomp : ∀ p, MvPowerSeries.subst F (F' p) = X p) : derivMat F' * derivMat F = 1 := by
  ext p j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [derivMat]
  rw [← derivMat_subst hF, hcomp, coeff_X]
  by_cases e : p = j
  · simp [e]
  · rw [ite_eq_right e,
      ite_eq_right fun h' => e (Finsupp.single_left_injective one_ne_zero h').symm]

variable {n h : ℕ}

/-- **The change of chart of a common flag and its inverse.** With the hypotheses of
`flagChange_comp` in both directions, the change of chart `S` and the reverse change `S'` are
integral without constant terms, mutually inverse formal maps, and their derivatives at the center
are integral and inverse to each other (so are their reductions). -/
theorem flagChange_inverse [NeZero h] {a₁ z₁ a₂ z₂ π π' : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) {d d' : Fin n → K} (hd : ∀ r, d r ≠ 0)
    (hd' : ∀ r, d' r ≠ 0) {q q' : ℕ → K}
    (hw : IndepVals fun j : Fin (paramCount a₁ z₁) => v (q j))
    (hw' : IndepVals fun j : Fin (paramCount a₂ z₂) => v (q' j))
    (hq : ∀ i, q i ≠ 0) (hq' : ∀ i, q' i ≠ 0) {b₀ b₀' : Matrix (Fin n) (Fin n) K}
    (hb₀ : InUpperBorel b₀) (hb₀' : InUpperBorel b₀')
    (hc : diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀)
    (hc' : diagonal d' * permBlock π' * chartMatrix a₂ z₂ q' = chartMatrix a₁ z₁ q * b₀')
    (hMM : diagonal d' * permBlock π' * (diagonal d * permBlock π) = 1)
    (hMM' : diagonal d * permBlock π * (diagonal d' * permBlock π') = 1)
    (hR : InRichardson a₂ z₂ (rotRep d π a₁ z₁ q (relVar (K := K) (paramCount a₁ z₁) h)))
    (hR' : InRichardson a₁ z₁ (rotRep d' π' a₂ z₂ q' (relVar (K := K) (paramCount a₂ z₂) h))) :
    (∀ p, flagChange hz₂ d π a₁ z₁ q q' h p ∈ intSeries v _ ∧
      constantCoeff (flagChange hz₂ d π a₁ z₁ q q' h p) = 0) ∧
    (∀ p, flagChange hz₁ d' π' a₂ z₂ q' q h p ∈ intSeries v _ ∧
      constantCoeff (flagChange hz₁ d' π' a₂ z₂ q' q h p) = 0) ∧
    (∀ p, MvPowerSeries.subst (flagChange hz₂ d π a₁ z₁ q q' h)
      (flagChange hz₁ d' π' a₂ z₂ q' q h p) = X p) ∧
    (∀ p, MvPowerSeries.subst (flagChange hz₁ d' π' a₂ z₂ q' q h)
      (flagChange hz₂ d π a₁ z₁ q q' h p) = X p) ∧
    derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) * derivMat (flagChange hz₂ d π a₁ z₁ q q' h) = 1 ∧
    derivMat (flagChange hz₂ d π a₁ z₁ q q' h) * derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) = 1 ∧
    (∀ p p', 0 ≤ v (derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p p')) ∧
    ∀ p p', 0 ≤ v (derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) p p') := by
  have h1 := flagChange_mem (v := v) (h := h) hz₁ hz₂ hd hw hq' hb₀ hc
  have h2 := flagChange_mem (v := v) (h := h) hz₂ hz₁ hd' hw' hq hb₀' hc'
  have o1 : ∀ p, OrdGe 1 (flagChange hz₂ d π a₁ z₁ q q' h p) := fun p => ordGe_one_iff.mpr (h1 p).2
  have o2 : ∀ p, OrdGe 1 (flagChange hz₁ d' π' a₂ z₂ q' q h p) := fun p =>
    ordGe_one_iff.mpr (h2 p).2
  have c1 := flagChange_comp (v := v) (h := h) hz₁ hz₂ hd hw hq hq' hb₀ hb₀' hc hc' hMM hR
  have c2 := flagChange_comp (v := v) (h := h) hz₂ hz₁ hd' hw' hq' hq hb₀' hb₀ hc' hc hMM' hR'
  exact ⟨h1, h2, c1, c2, derivMat_mul_eq_one o1 c1, derivMat_mul_eq_one o2 c2,
    fun p p' => (h1 p).1 _, fun p p' => (h2 p).1 _⟩

end Counting
