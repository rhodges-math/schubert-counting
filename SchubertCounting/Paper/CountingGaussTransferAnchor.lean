module

public import SchubertCounting.Paper.CountingGaussTransferFraction
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Gauss values of separate anchors

After adjoining separate anchor indeterminates, the polynomial summands in a
row have disjoint supports. The Gauss value of the row is the minimum of the
summand values, including when coefficient values cause ties.
-/

@[expose] public section

namespace Counting

open MvPolynomial Finset

variable {K Γ σ ι : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The numerator of a row after introducing one independent indeterminate per anchor. -/
noncomputable def anchoredNumerator [Fintype ι] (f : ι → MvPolynomial σ K) :
    MvPolynomial (σ ⊕ ι) K :=
  ∑ j, rename Sum.inl (f j) * X (Sum.inr j)

private theorem anchorTerm_exponent [DecidableEq ι] (f : MvPolynomial σ K) (i j : ι)
    {m : (σ ⊕ ι) →₀ ℕ} (hm : m ∈ (rename Sum.inl f * X (Sum.inr i)).support) :
    m (Sum.inr j) = if i = j then 1 else 0 := by
  classical
  rw [support_mul_X, mem_map] at hm
  obtain ⟨u, hu, rfl⟩ := hm
  rw [support_rename_of_injective Sum.inl_injective, mem_image] at hu
  obtain ⟨u', _, rfl⟩ := hu
  change ((u'.mapDomain Sum.inl + Finsupp.single (Sum.inr i) 1) :
    (σ ⊕ ι) →₀ ℕ) (Sum.inr j) = _
  have hz : Sum.inr j ∉ Set.range (Sum.inl : σ → σ ⊕ ι) := by simp
  rw [add_apply, Finsupp.mapDomain_of_notMem_range _ _ hz, zero_add,
    Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

private theorem anchorTerm_disjoint (f : ι → MvPolynomial σ K) :
    Pairwise fun i j => Disjoint (rename Sum.inl (f i) * X (Sum.inr i)).support
      (rename Sum.inl (f j) * X (Sum.inr j)).support := by
  classical
  intro i j hij
  rw [Finset.disjoint_left]
  intro m hi hj
  have h₁ : m (Sum.inr i) = 1 := by
    simpa using anchorTerm_exponent (f i) i i hi
  have h₂ := anchorTerm_exponent (f j) j i hj
  simp only [ite_eq_right hij.symm] at h₂
  exact one_ne_zero (h₁.symm.trans h₂)

private theorem weightedGauss_sum_le_term [Fintype ι] {τ : Type*}
    (v : AddValuation K (WithTop Γ)) (w : (τ →₀ ℕ) →+ Γ) (f : ι → MvPolynomial τ K)
    (hd : Pairwise fun i j => Disjoint (f i).support (f j).support) (i : ι) :
    weightedGauss v w (∑ j, f j) ≤ weightedGauss v w (f i) := by
  classical
  by_cases h : f i = 0
  · simp [h]
  obtain ⟨m, hm, hw⟩ := exists_weightedGauss_eq v w h
  have he : (∑ j, f j).coeff m = (f i).coeff m := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · intro j _ hj
      exact notMem_support_iff.mp ((Finset.disjoint_left.mp (hd hj.symm)) hm)
    · simp
  rw [hw]
  exact (weightedGauss_le_term v w _ m).trans (by rw [weightedTerm, weightedTerm, he])

variable [Fintype σ] [Fintype ι]

/-- The Gauss value of a row numerator is the minimum of its anchored terms. -/
theorem weightedGauss_anchoredNumerator (v : AddValuation K (WithTop Γ))
    (w : ((σ ⊕ ι) →₀ ℕ) →+ Γ) (f : ι → MvPolynomial σ K) :
    weightedGauss v w (anchoredNumerator f) =
      univ.inf (fun i => weightedGauss v w (rename Sum.inl (f i) * X (Sum.inr i))) := by
  classical
  apply le_antisymm
  · exact Finset.le_inf_iff.mpr fun i _ =>
      weightedGauss_sum_le_term v w _ (anchorTerm_disjoint f) i
  · have h := (weightedGaussVal v w).map_le_sum (s := (univ : Finset ι))
      (f := fun i => rename Sum.inl (f i) * X (Sum.inr i))
      (g := univ.inf fun i => weightedGauss v w (rename Sum.inl (f i) * X (Sum.inr i)))
      fun i hi => by rw [weightedGaussVal_apply]; exact inf_le hi
    exact h

end Counting
