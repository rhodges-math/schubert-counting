module

public import SchubertCounting.Paper.CountingGaussTransferBounds
public import SchubertCounting.SkewFields.Systems

/-!
# Positive-valuation perturbations of a square

If every entry of an error matrix has positive value, multiplying a column
by the identity plus that matrix preserves the least column value. This
gives invertibility and a uniform lower bound on the inverse.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {K ι : Type*} [DivisionRing K] [Fintype ι] [DecidableEq ι]

/-- A coordinate of least finite value retains its value under a positive
matrix perturbation of the identity. -/
theorem val_mulVec_one_add_eq (ν : AddValuation K (WithTop ℝ)) (E : Matrix ι ι K)
    {a : ℝ} (ha : 0 < a) (hE : ∀ i j, (a : WithTop ℝ) ≤ ν (E i j))
    (x : ι → K) (i : ι) (hi : ∀ j, ν (x i) ≤ ν (x j)) (hx : x i ≠ 0) :
    ν (((1 + E) *ᵥ x) i) = ν (x i) := by
  have hb : ν (x i) < (a : WithTop ℝ) + ν (x i) := by
    rw [← coe_val0 ν hx, ← WithTop.coe_add, WithTop.coe_lt_coe]
    exact lt_add_of_pos_left _ ha
  have h := hb.trans_le (val_mulVec_lower ν E x hE hi i)
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, ν.map_add_eq_of_lt_left h]

/-- The identity plus a positive-valuation matrix is invertible. -/
theorem isUnit_one_add_of_val_pos (ν : AddValuation K (WithTop ℝ)) (E : Matrix ι ι K)
    {a : ℝ} (ha : 0 < a) (hE : ∀ i j, (a : WithTop ℝ) ≤ ν (E i j)) :
    IsUnit (1 + E) := by
  rw [isUnit_iff_mulVec_eq_zero]
  intro x hx
  by_contra hn
  have hex : ∃ k, x k ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨k, hk⟩ := hex
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => ν (x i)) ⟨k, Finset.mem_univ k⟩
  have hi : x i ≠ 0 := by
    intro h
    have htop : (⊤ : WithTop ℝ) ≤ ν (x k) := by
      simpa only [h, ν.map_zero] using hmin k (Finset.mem_univ k)
    exact hk (ν.top_iff.mp (top_le_iff.mp htop))
  have h := val_mulVec_one_add_eq ν E ha hE x i (fun j => hmin j (Finset.mem_univ j)) hi
  rw [hx, Pi.zero_apply, ν.map_zero] at h
  exact hi (ν.top_iff.mp h.symm)

/-- The inverse of the identity plus a positive-valuation perturbation has
entrywise nonnegative value. -/
theorem val_inv_one_add_nonneg (ν : AddValuation K (WithTop ℝ)) (E : Matrix ι ι K)
    {a : ℝ} (ha : 0 < a) (hE : ∀ i j, (a : WithTop ℝ) ≤ ν (E i j))
    (U : (Matrix ι ι K)ˣ) (hU : (U : Matrix ι ι K) = 1 + E) (k j : ι) :
    0 ≤ ν ((↑U⁻¹ : Matrix ι ι K) k j) := by
  let x (l : ι) := (↑U⁻¹ : Matrix ι ι K) l j
  change 0 ≤ ν (x k)
  by_contra! hk
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => ν (x i)) ⟨k, Finset.mem_univ k⟩
  have hneg := (hmin k (Finset.mem_univ k)).trans_lt hk
  have hi : x i ≠ 0 := fun h => by simp [h] at hneg
  have h := val_mulVec_one_add_eq ν E ha hE x i (fun l => hmin l (Finset.mem_univ l)) hi
  rw [← hU] at h
  have hcol := congrArg (fun M : Matrix ι ι K => M i j) U.mul_inv
  change ν (((U : Matrix ι ι K) *ᵥ x) i) = _ at h
  change ((U : Matrix ι ι K) *ᵥ x) i = (1 : Matrix ι ι K) i j at hcol
  rw [hcol] at h
  have h1 : 0 ≤ ν ((1 : Matrix ι ι K) i j) := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  rw [h] at h1
  exact hneg.not_ge h1

end Counting
