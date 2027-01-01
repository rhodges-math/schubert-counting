module

public import SchubertCounting.Paper.CountingFullDifferentialPivotCost

/-! # A common affine pivot reflection in the full row coordinates -/

@[expose] public section

namespace Counting.FullDifferential

open scoped TensorProduct

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable [DecidableEq ι]

/-- The shift of the two changed pivot positions after the swap. -/
def logReflectionShift (l r : ι) (u : V) : ι → V :=
  fun i => if i = l then -u else if i = r then u else 0

/-- Reflection of the whole pivot vector, supported on the chosen two positions. -/
def logReflection (l r : ι) (u : V) (a : ι → V) : ι → V :=
  logReflectionShift l r u + a ∘ Equiv.swap l r

/-- At the two exchanged positions the reflection is the pivot reflection. -/
theorem logReflection_pair {l r : ι} (hne : l ≠ r) (u : V) (a : ι → V) :
    (logReflection l r u a l, logReflection l r u a r) = pivotReflect u (a l, a r) := by
  apply Prod.ext
  · change (if l = l then -u else if l = r then u else 0) + a (Equiv.swap l r l) = a r - u
    rw [ite_eq_left rfl, Equiv.swap_apply_left, sub_eq_add_neg, add_comm]
  · change (if r = l then -u else if r = r then u else 0) + a (Equiv.swap l r r) = a l + u
    rw [ite_eq_right hne.symm, ite_eq_left rfl, Equiv.swap_apply_right, add_comm]

/-- Away from the two exchanged positions the reflection is the identity. -/
theorem logReflection_fixed {l r i : ι} (hl : i ≠ l) (hr : i ≠ r) (u : V) (a : ι → V) :
    logReflection l r u a i = a i := by
  simp only [logReflection, logReflectionShift, Pi.add_apply, Function.comp_apply,
    ite_eq_right hl, ite_eq_right hr, Equiv.swap_apply_of_ne_of_ne hl hr, zero_add]

/-- A reflected pivot pair and equality away from its two positions determine the full reflection.
-/
theorem eq_logReflection {a b : ι → V} {l r : ι} (hne : l ≠ r) (u : V)
    (hfix : ∀ i, i ≠ l → i ≠ r → b i = a i)
    (hpair : (b l, b r) = pivotReflect u (a l, a r)) : b = logReflection l r u a := by
  have hp := hpair.trans (logReflection_pair hne u a).symm
  funext i
  by_cases hl : i = l
  · rw [hl]
    exact congrArg Prod.fst hp
  by_cases hr : i = r
  · rw [hr]
    exact congrArg Prod.snd hp
  rw [hfix i hl hr, logReflection_fixed hl hr]

variable [Fintype ι]

/-- The full vector's reflection cost is its two-position reflection cost. -/
theorem logStepCost_reflection {l r : ι} (hne : l ≠ r) (a : ι → V) (u : V) :
    logStepCost (R := R) a (logReflection l r u a) = u ⊗ₜ[R] (a l + u - a r) := by
  have hp := logReflection_pair hne u a
  have hSum := (congrArg (fun p : V × V => p.1 + p.2) hp).trans (pivotReflect_sum u (a l, a r))
  rw [logStepCost_eq_pair hne (fun _ hl hr => logReflection_fixed hl hr u a) hSum,
    hp, logEdgeCost_reflect]

private theorem logPivotPairing_shift_swap {l r : ι} (hne : l ≠ r) (u : V) (a b : ι → V) :
    logPivotPairing (R := R) (logReflectionShift l r u)
        ((b ∘ Equiv.swap l r) - (a ∘ Equiv.swap l r)) =
      (-u) ⊗ₜ[R] (b r - a r) + u ⊗ₜ[R] (b l - a l) := by
  let t (i : ι) := (logReflectionShift l r u i) ⊗ₜ[R] (b (Equiv.swap l r i) - a (Equiv.swap l r i))
  have he : ∑ i, t i = ∑ i ∈ ({l, r} : Finset ι), t i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hl : i ≠ l := fun e => hi (by simp [e])
    have hr : i ≠ r := fun e => hi (by simp [e])
    simp [t, logReflectionShift, hl, hr]
  change (∑ i, t i) = _
  rw [he, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  simp [t, logReflectionShift, hne.symm]

/-- If a common affine reflection relates the two pairs of horizontal endpoints,
the two routes have the same logarithmic cost. -/
theorem logStepCost_square_common {l r : ι} (hne : l ≠ r) {a a' : ι → V}
    (h : LogPivotEdge a a') (u : V) :
    logStepCost (R := R) a (logReflection l r u a) +
      logStepCost (logReflection l r u a) (logReflection l r u a') =
        logStepCost a a' + logStepCost a' (logReflection l r u a') := by
  have he : logStepCost (R := R) (logReflection l r u a) (logReflection l r u a') =
      logStepCost a a' + ((-u) ⊗ₜ[R] (a' r - a r) + u ⊗ₜ[R] (a' l - a l)) := by
    unfold logReflection
    rw [logStepCost_translate (h.comp (Equiv.swap l r)), logStepCost_comp h,
      logPivotPairing_shift_swap hne]
  rw [he, logStepCost_reflection hne, logStepCost_reflection hne]
  simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.neg_tmul]
  abel

omit [DecidableEq ι] in
/-- When all four edges are supported on the same pair, their two-position identity
implies the identity in the full pivot vectors. -/
theorem logStepCost_square_of_pair {l r : ι} (hne : l ≠ r) (a b a' b' : ι → V)
    (hFix : ∀ i, i ≠ l → i ≠ r → b i = a i ∧ a' i = a i ∧ b' i = a i)
    (hSum : b l + b r = a l + a r ∧ a' l + a' r = a l + a r ∧ b' l + b' r = a l + a r)
    (h : logEdgeCost (R := R) (a l, a r) (b l, b r) + logEdgeCost (b l, b r) (b' l, b' r) =
      logEdgeCost (a l, a r) (a' l, a' r) + logEdgeCost (a' l, a' r) (b' l, b' r)) :
    logStepCost (R := R) a b + logStepCost b b' = logStepCost a a' + logStepCost a' b' := by
  rw [logStepCost_eq_pair hne (fun i hl hr => (hFix i hl hr).1) hSum.1,
    logStepCost_eq_pair hne (fun i hl hr => (hFix i hl hr).2.2.trans (hFix i hl hr).1.symm)
      (hSum.2.2.trans hSum.1.symm),
    logStepCost_eq_pair hne (fun i hl hr => (hFix i hl hr).2.1) hSum.2.1,
    logStepCost_eq_pair hne (fun i hl hr => (hFix i hl hr).2.2.trans (hFix i hl hr).2.1.symm)
      (hSum.2.2.trans hSum.2.1.symm)]
  exact h

end Counting.FullDifferential
