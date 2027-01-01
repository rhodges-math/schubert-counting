module

public import SchubertCounting.Paper.CountingTriangleLatticePivots
public import SchubertCounting.Paper.CountingTriangleLatticeSquare

/-! # Telescoping the exchange tensors of the flag triangle -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]

/-- The diagonal pairing of pivot vectors. -/
noncomputable def pivotPairing (a b : ι → V) : V ⊗[ℚ] V :=
  ∑ i, a i ⊗ₜ[ℚ] b i

/-- The tensor contribution of an edge of pivot vectors. -/
noncomputable def pivotStepCost (a b : ι → V) : V ⊗[ℚ] V :=
  (1 / 2 : ℚ) • pivotPairing (a + b) (b - a)

/-- The pivot pairing is additive in the second argument. -/
theorem pivotPairing_add_right (a b c : ι → V) :
    pivotPairing a (b + c) = pivotPairing a b + pivotPairing a c := by
  simp only [pivotPairing, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]

/-- The pivot pairing is subtractive in the second argument. -/
theorem pivotPairing_sub_right (a b c : ι → V) :
    pivotPairing a (b - c) = pivotPairing a b - pivotPairing a c := by
  simp only [pivotPairing, Pi.sub_apply, TensorProduct.tmul_sub, Finset.sum_sub_distrib]

/-- The pivot pairing with zero is zero. -/
@[simp]
theorem pivotPairing_zero_right (a : ι → V) : pivotPairing a 0 = 0 := by
  simp [pivotPairing]

/-- Shifting the two ends of an edge adds the pairing with the shift and the edge difference. -/
theorem pivotStepCost_translate (δ a b : ι → V) :
    pivotStepCost (δ + a) (δ + b) = pivotStepCost a b + pivotPairing δ (b - a) := by
  simp only [pivotStepCost, pivotPairing, Finset.smul_sum, ← Finset.sum_add_distrib,
    Pi.add_apply, Pi.sub_apply, add_sub_add_left_eq_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [TensorProduct.add_tmul, smul_add]
  module

/-- When only two pivots change, the edge tensor is their reflected contribution. -/
theorem PivotExchange.stepCost {a b : ι → V} {ξ η : V} (e : PivotExchange a b ξ η) :
    pivotStepCost a b = ξ ⊗ₜ[ℚ] η := by
  classical
  let t (i : ι) := (1 / 2 : ℚ) • ((a i + b i) ⊗ₜ[ℚ] (b i - a i))
  have heq : ∑ i, t i = ∑ i ∈ ({e.left, e.right} : Finset ι), t i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn (hl : i = e.left ∨ i = e.right) : False := hi (by simpa using hl)
    rw [show t i = 0 by
      simp [t, e.fixed i (fun he => hn (.inl he)) (fun he => hn (.inr he))]]
  have hη : η = a e.left + ξ - a e.right := by
    rw [← e.right_xi, e.right_eta]
    abel
  unfold pivotStepCost pivotPairing
  rw [Finset.smul_sum]
  change ∑ i, t i = _
  rw [heq, Finset.sum_insert (by simpa using e.distinct), Finset.sum_singleton]
  simp only [t, ← smul_add, e.left_xi, e.right_xi, hη]
  exact pivotEdgeCost_reflect ξ (a e.left, a e.right)

/-- Summing the local squares along a row reversal leaves only the column edges at the two
ends of the reversal. -/
theorem column_change_telescoping {r : ℕ} (a b : ℕ → ι → V)
    (h : ∀ i < r, pivotStepCost (a i) (a (i + 1)) + pivotStepCost (a (i + 1)) (b (i + 1)) =
      pivotStepCost (a i) (b i) + pivotStepCost (b i) (b (i + 1))) :
    (∑ i ∈ Finset.range r, pivotStepCost (b i) (b (i + 1))) -
      (∑ i ∈ Finset.range r, pivotStepCost (a i) (a (i + 1))) =
        pivotStepCost (a r) (b r) - pivotStepCost (a 0) (b 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hp := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self r)))
      have he : pivotStepCost (b r) (b (r + 1)) - pivotStepCost (a r) (a (r + 1)) =
          pivotStepCost (a (r + 1)) (b (r + 1)) - pivotStepCost (a r) (b r) := by
        calc
          _ = (pivotStepCost (a r) (b r) + pivotStepCost (b r) (b (r + 1))) -
              (pivotStepCost (a r) (a (r + 1)) + pivotStepCost (a r) (b r)) := by abel
          _ = _ := by rw [← h r (Nat.lt_succ_self r)]; abel
      simp only [Finset.sum_range_succ]
      rw [add_sub_add_comm, hp, he]
      abel

/-- The three-flag tensor follows by summing the column changes on the normalized prefixes.
The fixed shift is the target diagonal and the lower pivots start at zero. -/
theorem triangle_tensor_telescoping {r : ℕ} (δ : ι → V) (p : ℕ → ι → V)
    (F G H : ℕ → V ⊗[ℚ] V) (T : V ⊗[ℚ] V)
    (hp₀ : p 0 = 0) (hG₀ : G 0 = 0) (hF₀ : F 0 - H 0 = T)
    (hF : ∀ i < r, (F (i + 1) - H (i + 1)) - (F i - H i) =
      -pivotStepCost (δ + p i) (δ + p (i + 1)))
    (hG : ∀ i < r, G (i + 1) - G i = -pivotStepCost (p i) (p (i + 1))) :
    T + pivotPairing δ δ =
      F r - G r - H r + pivotPairing δ (δ + p r) := by
  have hpath (j) (hj : j ≤ r) : F j - H j = T + G j - pivotPairing δ (p j) := by
    induction j with
    | zero => simp [hp₀, hG₀, hF₀]
    | succ j ih =>
        have hj' : j < r := hj
        have h₁ := hF j hj'
        rw [pivotStepCost_translate, pivotPairing_sub_right] at h₁
        calc
          _ = (F j - H j) + ((F (j + 1) - H (j + 1)) - (F j - H j)) := by abel
          _ = _ := by rw [h₁, ih hj'.le, neg_add, ← hG j hj']; abel
  have hr := hpath r le_rfl
  rw [pivotPairing_add_right]
  calc
    _ = (T + G r - pivotPairing δ (p r)) - G r +
        (pivotPairing δ δ + pivotPairing δ (p r)) := by abel
    _ = _ := by rw [← hr]; abel

end Counting
