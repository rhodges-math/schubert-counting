module

public import SchubertCounting.Paper.CountingFullDifferentialExchange

/-! # Logarithmic pivot costs in the full row coordinates -/

@[expose] public section

namespace Counting.FullDifferential

open scoped TensorProduct

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An edge changes at most two pivots, and the two changes sum to zero. -/
def LogPivotEdge (a b : ι → V) : Prop :=
  a = b ∨ ∃ l r, l ≠ r ∧
    (∀ i, i ≠ l → i ≠ r → b i = a i) ∧ b l + b r = a l + a r

/-- The quadratic correction is the tensor square of either changed pivot's increment. -/
noncomputable def logEdgeCorrection (a b : ι → V) : V ⊗[R] V := by
  classical
  exact if h : ∃ i, a i ≠ b i then
      (b h.choose - a h.choose) ⊗ₜ[R] (b h.choose - a h.choose) else 0

/-- A trivial edge has zero correction. -/
@[simp]
theorem logEdgeCorrection_self (a : ι → V) : logEdgeCorrection (R := R) a a = 0 := by
  simp [logEdgeCorrection]

/-- For an edge changing the pivots at `l` and `r`, the correction is the tensor square of the
increment at `r`. -/
theorem logEdgeCorrection_eq_pair {a b : ι → V} {l r : ι}
    (h : ∀ i, i ≠ l → i ≠ r → b i = a i) (hSum : b l + b r = a l + a r) :
    logEdgeCorrection (R := R) a b = (b r - a r) ⊗ₜ[R] (b r - a r) := by
  classical
  unfold logEdgeCorrection
  by_cases hChange : ∃ i, a i ≠ b i
  · rw [dite_eq_left hChange]
    by_cases hr : hChange.choose = r
    · rw [hr]
    · have hl : hChange.choose = l := by
        by_contra hn
        exact hChange.choose_spec (h _ hn hr).symm
      have he : b l - a l = -(b r - a r) := by
        have hl' : b l = a l + a r - b r := eq_sub_of_add_eq hSum
        rw [hl']
        abel
      rw [hl, he, TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]
  · rw [dite_eq_right hChange]
    have hr : a r = b r := Classical.not_not.mp fun hn => hChange ⟨r, hn⟩
    rw [hr, sub_self, TensorProduct.zero_tmul]

/-- Pivot edges are preserved by permuting the index set. -/
theorem LogPivotEdge.comp {a b : ι → V} (h : LogPivotEdge a b) (e : Equiv.Perm ι) :
    LogPivotEdge (a ∘ e) (b ∘ e) := by
  rcases h with rfl | ⟨l, r, hne, hfix, hsum⟩
  · exact .inl rfl
  · refine .inr ⟨e.symm l, e.symm r, e.symm.injective.ne hne, ?_, ?_⟩
    · intro i hl hr
      exact hfix (e i) (fun e' => hl (by rw [← e', Equiv.symm_apply_apply]))
        (fun e' => hr (by rw [← e', Equiv.symm_apply_apply]))
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hsum

/-- Pivot edges are symmetric. -/
theorem LogPivotEdge.symm {a b : ι → V} (h : LogPivotEdge a b) : LogPivotEdge b a := by
  rcases h with rfl | ⟨l, r, hne, hfix, hsum⟩
  · exact .inl rfl
  · exact .inr ⟨l, r, hne, fun i hl hr => (hfix i hl hr).symm, hsum.symm⟩

private theorem logEdgeCorrection_comp {a b : ι → V} (h : LogPivotEdge a b) (e : Equiv.Perm ι) :
    logEdgeCorrection (R := R) (a ∘ e) (b ∘ e) = logEdgeCorrection a b := by
  rcases h with rfl | ⟨l, r, hne, hfix, hsum⟩
  · simp
  · have hfix' (i) (hl : i ≠ e.symm l) (hr : i ≠ e.symm r) : (b ∘ e) i = (a ∘ e) i :=
      hfix (e i) (fun e' => hl (by rw [← e', Equiv.symm_apply_apply]))
        (fun e' => hr (by rw [← e', Equiv.symm_apply_apply]))
    have hsum' : (b ∘ e) (e.symm l) + (b ∘ e) (e.symm r) =
        (a ∘ e) (e.symm l) + (a ∘ e) (e.symm r) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hsum
    rw [logEdgeCorrection_eq_pair hfix' hsum', logEdgeCorrection_eq_pair hfix hsum]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

private theorem logEdgeCorrection_translate {a b : ι → V} (h : LogPivotEdge a b) (δ : ι → V) :
    logEdgeCorrection (R := R) (δ + a) (δ + b) = logEdgeCorrection a b := by
  rcases h with rfl | ⟨l, r, hne, hfix, hsum⟩
  · simp
  · have hfix' (i) (hl : i ≠ l) (hr : i ≠ r) : (δ + b) i = (δ + a) i :=
      congrArg (δ i + ·) (hfix i hl hr)
    have hsum' : (δ + b) l + (δ + b) r = (δ + a) l + (δ + a) r := by
      simp only [Pi.add_apply]
      rw [add_add_add_comm (δ l) (b l) (δ r) (b r), hsum,
      add_add_add_comm (δ l) (δ r) (a l) (a r)]
    rw [logEdgeCorrection_eq_pair hfix' hsum', logEdgeCorrection_eq_pair hfix hsum]
    simp only [Pi.add_apply, add_sub_add_left_eq_sub]

variable [Fintype ι]

/-- Coordinatewise pairing of two logarithmic pivot vectors. -/
noncomputable def logPivotPairing (a b : ι → V) : V ⊗[R] V :=
  ∑ i, a i ⊗ₜ[R] b i

/-- The full edge cost is linear in the pivot increments plus their two-pivot correction. -/
noncomputable def logStepCost (a b : ι → V) : V ⊗[R] V :=
  logPivotPairing a (b - a) + logEdgeCorrection a b

/-- A trivial step has zero cost. -/
@[simp]
theorem logStepCost_self (a : ι → V) : logStepCost (R := R) a a = 0 := by
  simp [logStepCost, logPivotPairing]

/-- For an edge changing the pivots at `l ≠ r`, the step cost is the edge cost of the two changed
pivots. -/
theorem logStepCost_eq_pair {a b : ι → V} {l r : ι} (hne : l ≠ r)
    (h : ∀ i, i ≠ l → i ≠ r → b i = a i) (hSum : b l + b r = a l + a r) :
    logStepCost (R := R) a b = logEdgeCost (a l, a r) (b l, b r) := by
  classical
  unfold logStepCost logPivotPairing logEdgeCost
  rw [logEdgeCorrection_eq_pair h hSum]
  let t (i : ι) := a i ⊗ₜ[R] (b i - a i)
  have he : ∑ i, t i = t l + t r := by
    calc
      _ = ∑ i ∈ ({l, r} : Finset ι), t i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hl : i ≠ l := fun e => hi (by simp [e])
        have hr : i ≠ r := fun e => hi (by simp [e])
        simp [t, h i hl hr]
      _ = _ := by rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  change (∑ i, t i) + _ = t l + t r + _
  rw [he]

/-- Reversing a pivot edge negates its cost. -/
theorem logStepCost_reverse {a b : ι → V} (h : LogPivotEdge a b) :
    logStepCost (R := R) b a = -logStepCost a b := by
  rcases h with rfl | ⟨l, r, hne, hfix, hSum⟩
  · simp
  · rw [logStepCost_eq_pair hne (fun i hl hr => (hfix i hl hr).symm) hSum.symm,
      logStepCost_eq_pair hne hfix hSum]
    exact logEdgeCost_reverse (a l, a r) (b l, b r) hSum

/-- The step cost of a pivot edge is invariant under permuting the index set. -/
theorem logStepCost_comp {a b : ι → V} (h : LogPivotEdge a b) (e : Equiv.Perm ι) :
    logStepCost (R := R) (a ∘ e) (b ∘ e) = logStepCost a b := by
  unfold logStepCost logPivotPairing
  rw [logEdgeCorrection_comp h e]
  congr 1
  exact Equiv.sum_comp e (fun i => a i ⊗ₜ[R] (b i - a i))

/-- A common translation contributes the pairing of its shift with the pivot increment. -/
theorem logStepCost_translate {a b : ι → V} (h : LogPivotEdge a b) (δ : ι → V) :
    logStepCost (R := R) (δ + a) (δ + b) =
      logStepCost a b + logPivotPairing δ (b - a) := by
  unfold logStepCost logPivotPairing
  rw [logEdgeCorrection_translate h δ]
  simp only [Pi.add_apply, Pi.sub_apply, add_sub_add_left_eq_sub,
    TensorProduct.add_tmul, Finset.sum_add_distrib]
  abel

end Counting.FullDifferential
