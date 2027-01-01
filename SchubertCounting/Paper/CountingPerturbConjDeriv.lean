module

public import SchubertCounting.Paper.CountingPerturbConjEquiv

/-! # The derivative of a change of chart preserves the diagonal subspace

Its reduced derivative is invertible and carries the diagonal subspace onto the diagonal
subspace. Taking first variations in the multiplier variables of the
equivariance `flagChange_diag` with the chain rule `derivMat_subst`, the derivative of the change of
chart sends the vector `(l_c - l_p)` of the old chart to the vector `(l'_c - l'_p)` of the new
chart, `l' = l ∘ π⁻¹` (**`flagChange_diagVec`**). As `l ↦ l ∘ π⁻¹` is bijective, the diagonal
subspace is carried onto the diagonal subspace.
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- A series in the chart variables alone has no first variation in the multipliers. -/
theorem coeff_inr_subst_chartIncl {a z : Equiv.Perm (Fin n)}
    (f : MvPowerSeries (Fin (paramCount a z) × Fin h × Fin h) K) (t : Fin n × Fin h × Fin h) :
    coeff (Finsupp.single (Sum.inr t) 1)
      (MvPowerSeries.subst (chartIncl (K := K) a z h) f) = 0 := by
  classical
  have := derivMat_subst (G := chartIncl (K := K) a z h)
    (fun _ => ordGe_one_iff.mpr (constantCoeff_X _)) (fun _ : Unit => f) () (Sum.inr t)
  rw [this]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [chartIncl, coeff_X, ite_eq_right fun e => ?_, mul_zero]
  exact absurd (Finsupp.single_left_injective one_ne_zero e) (by simp)

/-- **The derivative of the change of chart on the diagonal subspace**: it sends `(l_c - l_p)` on
the old chart to `(l'_c - l'_p)` on the new chart, `l' = l ∘ π⁻¹`. -/
theorem flagChange_diagVec [NeZero h] {a₁ z₁ a₂ z₂ π : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) {d : Fin n → K} (hd : ∀ r, d r ≠ 0)
    {q q' : ℕ → K} (hw : IndepVals fun j : Fin (paramCount a₁ z₁) => v (q j))
    (hq' : ∀ i, q' i ≠ 0) {b₀ : Matrix (Fin n) (Fin n) K} (hb₀ : InUpperBorel b₀)
    (hc : diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀)
    (hR : InRichardson a₂ z₂ (rotRep d π a₁ z₁ q (relVar (K := K) (paramCount a₁ z₁) h)))
    (l : Fin n × Fin h × Fin h → K) (p : Fin (paramCount a₂ z₂) × Fin h × Fin h) :
    ∑ k, derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p k * diagVec a₁ z₁ h l k =
      diagVec a₂ z₂ h (fun t => l (π.symm t.1, t.2)) p := by
  classical
  have hS := flagChange_mem (v := v) (h := h) hz₁ hz₂ hd hw hq' hb₀ hc
  have hT := hasSubst_diagChange (v := v) (h := h) hz₁ hz₂ hd hw hq' hb₀ hc
  have hT0 : ∀ s, OrdGe 1 (diagChange hz₂ d π a₁ z₁ q q' h s) := by
    rintro (p' | t)
    · exact ordGe_one_iff.mpr (constantCoeff_subst_eq_zero hasSubst_chartIncl
        (fun _ => constantCoeff_X _) (hS p').2)
    · exact ordGe_one_iff.mpr (constantCoeff_X _)
  -- first variation of the equivariance in the multiplier `t`
  have key : ∀ t : Fin n × Fin h × Fin h,
      ∑ k, derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p k *
          derivMat (diagRel (K := K) a₁ z₁ h) k (Sum.inr t) =
        derivMat (diagRel (K := K) a₂ z₂ h) p (Sum.inr (π t.1, t.2)) := by
    intro t
    have e := congrArg (coeff (Finsupp.single (Sum.inr t) 1))
      (flagChange_diag (v := v) hz₁ hz₂ hd hw hq' hb₀ hc hR p)
    rw [derivMat_subst (fun k => ordGe_one_iff.mpr (constantCoeff_diagRel k)),
      derivMat_subst hT0, Fintype.sum_sum_type] at e
    simp only [diagChange, Sum.elim_inl, Sum.elim_inr, coeff_inr_subst_chartIncl, mul_zero,
      Finset.sum_const_zero, zero_add, coeff_X] at e
    simp only [derivMat]
    rw [e, Finset.sum_eq_single (π t.1, t.2)]
    · simp
    · intro t' _ ht'
      rw [ite_eq_right fun e' => ?_, mul_zero]
      apply ht'
      have := Sum.inr_injective (Finsupp.single_left_injective one_ne_zero e')
      subst this
      simp
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hdv : ∀ k, diagVec a₁ z₁ h l k =
      ∑ t, derivMat (diagRel (K := K) a₁ z₁ h) k (Sum.inr t) * l t := fun k =>
    ((derivMat_diagRel k).2 l).symm
  simp only [hdv, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, key]
  rw [← (derivMat_diagRel (K := K) p).2]
  exact Fintype.sum_equiv ((Equiv.prodCongr π (Equiv.refl _))) _ _ fun t => by
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.symm_apply_apply]

end Counting
