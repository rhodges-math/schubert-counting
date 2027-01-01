module

public import SchubertCounting.Paper.CountingResidueAnchorIndependence

/-! # Normalized coefficients of a weighted anchor expansion -/

@[expose] public section

namespace Counting

variable {Γ k K ι J : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype J]

/-- When a nonzero target value lies in a designated anchor's value coset, the
associated normalized coefficient is the unique unit of the expansion. -/
theorem normalized_anchor_sum_values
    (ν : AddValuation K (WithTop Γ)) (q : ι → K) (g : J → K)
    (hq : ∀ i, q i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hInd : LinearIndependent ℚ (Sum.elim (fun j => val0 ν (g j)) (fun i => val0 ν (q i))))
    {t : K} (ht : t ≠ 0) (j₀ : J)
    (hCoset : val0 ν t - val0 ν (g j₀) ∈ Submodule.span ℚ (Set.range fun i => val0 ν (q i)))
    (c : J → K) (hc : ∀ j, c j ∈ IntermediateField.adjoin k (Set.range q))
    (hSum : ∑ j, c j * g j = t) :
    ν ((c j₀ * g j₀) / t) = 0 ∧ ∀ j, j ≠ j₀ → 0 < ν ((c j * g j) / t) := by
  classical
  have hNonzero : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact ht (hSum.symm.trans (Finset.sum_eq_zero fun j _ => by rw [h j, zero_mul]))
  have hW : LinearIndependent ℚ (fun i => val0 ν (q i)) := hInd.comp Sum.inr Sum.inr_injective
  obtain ⟨j, hj, hjVal, hOther⟩ := valued_anchor_sum_minimum ν q g hq hg hConst hInd c hc hNonzero
  rw [hSum] at hjVal
  have hVal : val0 ν (c j * g j) = val0 ν t := by
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν (mul_ne_zero hj (hg j)), coe_val0 ν ht, hjVal]
  have hShift := val0_mem_parameter_span ν q hq hConst hW (hc j) hj
  have hCompare : val0 ν (g j) + val0 ν (c j) = val0 ν (g j₀) + (val0 ν t - val0 ν (g j₀)) := by
    rw [add_comm (val0 ν (g j)), ← val0_mul ν hj (hg j), hVal]
    abel
  have hj₀ : j = j₀ := anchors_eq_of_value_cosets hInd hShift hCoset hCompare
  subst j
  have hpos := ν.toValuation.pos_iff.mpr ht
  refine ⟨?_, fun i hi => ?_⟩
  · change ν.toValuation ((c j₀ * g j₀) / t) = 1
    have he : ν.toValuation (c j₀ * g j₀) = ν.toValuation t := hjVal.symm
    rw [ν.toValuation.map_div, he, div_self hpos.ne']
  · change ν.toValuation ((c i * g i) / t) < 1
    rw [ν.toValuation.map_div, div_lt_one₀ hpos]
    exact hjVal.trans_lt (hOther i hi)

end Counting
