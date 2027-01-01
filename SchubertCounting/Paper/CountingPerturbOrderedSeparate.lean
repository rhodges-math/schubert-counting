module

public import SchubertCounting.Paper.CountingPerturbOrderedAnchor
public import SchubertCounting.Paper.CountingPerturbOrderedNeg

/-! # Separating the anchors

First take the input `I_h` at each anchor. For each matrix entry and each monomial in the
entries of `ξ, η`, the nonzero contributions from distinct anchors in the response
`g_e = ∑_j t_j Φ_{ej}(ξ, η)[B_j]` have distinct values. Indeed, the values of the `t_j` are
independent modulo the span of the chart values. The bound for the sum therefore holds separately
for each summand. Thus the bound holds for invertible `B`, and hence for all `B` by linearity,
since each matrix is a difference of two invertible matrices.

* `val_sum_le_of_distinct`: a sum of terms whose nonzero values are pairwise distinct has value
  at most the value of each term.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] {v : AddValuation K Γ₀}

/-- An element of value `⊤` is zero. -/
theorem eq_zero_of_val_top {x : K} (h : v x = ⊤) : x = 0 := by
  by_contra hx
  have h1 : v x + v x⁻¹ = 0 := by
    rw [← AddValuation.map_mul, mul_inv_cancel₀ hx, AddValuation.map_one]
  rw [h, top_add] at h1
  exact LinearOrderedAddCommGroupWithTop.top_ne_zero h1

/-- **Distinct values**: if the nonzero terms of a finite sum have pairwise distinct values, the
value of the sum is at most the value of every term. -/
theorem val_sum_le_of_distinct {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → K)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≠ 0 → y j ≠ 0 → v (y i) ≠ v (y j)) :
    ∀ j ∈ s, v (∑ i ∈ s, y i) ≤ v (y j) := by
  suffices H : (∀ j ∈ s, v (∑ i ∈ s, y i) ≤ v (y j)) ∧
      (∑ i ∈ s, y i = 0 ∨ ∃ j ∈ s, y j ≠ 0 ∧ v (∑ i ∈ s, y i) = v (y j)) from H.1
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≠ 0 → y j ≠ 0 → v (y i) ≠ v (y j) :=
      fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    obtain ⟨h1, h2⟩ := ih hd'
    rw [Finset.sum_insert ha]
    set S := ∑ i ∈ s, y i
    by_cases hv : v (y a) = v S
    · have hS : S = 0 := by
        rcases h2 with h | ⟨j, hj, hj0, hjv⟩
        · exact h
        · exfalso
          by_cases hya : y a = 0
          · rw [hya, AddValuation.map_zero, hjv] at hv
            exact hj0 (eq_zero_of_val_top hv.symm)
          · exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
              (fun h => ha (h ▸ hj)) hya hj0 (hv.trans hjv)
      have hya : y a = 0 := by
        rw [hS, AddValuation.map_zero] at hv; exact eq_zero_of_val_top hv
      refine ⟨fun j hj => ?_, Or.inl (by rw [hya, hS, add_zero])⟩
      rw [hya, zero_add]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hS, hya]
      · exact h1 j hj
    · have hmin := AddValuation.map_add_of_distinct_val v hv
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hmin]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (h1 j hj)
      · rcases le_total (v (y a)) (v S) with hle | hle
        · by_cases hya : y a = 0
          · exfalso; rw [hya, AddValuation.map_zero] at hle hv
            exact hv (le_antisymm hle le_top)
          · exact Or.inr ⟨a, Finset.mem_insert_self a s, hya, by rw [hmin, min_eq_left hle]⟩
        · rcases h2 with h | ⟨j, hj, hj0, hjv⟩
          · exfalso; rw [h, AddValuation.map_zero] at hle hv
            exact hv (le_antisymm le_top hle)
          · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, hj0, by
              rw [hmin, min_eq_right hle, hjv]⟩

section Linear

variable {n : ℕ} {z : Equiv.Perm (Fin n)} {R : Type*} [CommRing R] {ℓ h d : ℕ} (L : Label n d)
variable (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
  (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (e : LowerPos n) (f : AllowedPos z)

end Linear

end Counting
