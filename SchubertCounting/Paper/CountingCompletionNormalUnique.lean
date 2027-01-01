module

public import SchubertCounting.Paper.CountingCompletionNormalCols

/-!
# Starting bases and the auxiliary inverse

Let `L° D_0` be a basis of a lattice with `L°` lower unitriangular, `W = (L°)⁻¹`, and let `W'` be
lower unitriangular with `J = D_0⁻¹ W' L° D_0` integral. If the entries above row `i` of column `j`
of a lower unitriangular `M` satisfy the column conditions for `W`, then the prescribed parts
`f_{ij}` of the column conditions computed with `W` and with `W'` agree below the cutoff `d_i - d_j`
(`rowTarget_sub_ord`). Indeed `D_0⁻¹ W' M D_0 = J (D_0⁻¹ W M D_0)`, and in position `(i, j)` the
left multiplication by `J` adds only integral multiples of the earlier, integral, entries of the
scaled column; the unknown entry in row `i` cancels from the difference.

Two uses:
* `W'` the inverse factor of another basis `L°' D_0` of the same lattice (`rowTarget_indep`):
  the construction may start with any such basis;
* `W'` the auxiliary inverse `W^*` `W^*_{i,I} = -G_{i,I}(G_{I,I})⁻¹`:
  `g = -∑_{j ≤ k < i} W^*_{ik} L_{kj}` approximates `f_{ij}` to order `d_i - d_j`, as in the bound
  on the number of new states.
-/

@[expose] public section

namespace Counting

open Matrix

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- Products of lower unitriangular matrices are lower unitriangular. -/
theorem IsUnitri.mul {A B : Matrix (Fin s) (Fin s) (Laur D)} (hA : IsUnitri A) (hB : IsUnitri B) :
    IsUnitri (A * B) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i k with h | h
    · rw [hA.1 i k h, zero_mul]
    · rw [hB.1 k j (lt_of_le_of_lt h hij), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_)
      (fun h => absurd (Finset.mem_univ i) h), hA.2, hB.2, one_mul]
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hB.1 k i h, mul_zero]
    · rw [hA.1 i k h, zero_mul]

/-- **The prescribed parts for two starting factors agree below the cutoff.** With
`J = D_0⁻¹ W' L° D_0` integral (`hJ`) and the column conditions for `W` above row `i` of column `j`,
the parts `f_{ij}` of the column conditions for `W'` and for `W` differ by terms of order at least
`d_i - d_j`.
-/
theorem rowTarget_sub_ord {W W' Lc M : Matrix (Fin s) (Fin s) (Laur D)} {dd : Fin s → ℤ}
    (hLW : Lc * W = 1) (hW : IsUnitri W) (hW' : IsUnitri W') (hLc : IsUnitri Lc)
    (hM : IsUnitri M) (hJ : ∀ i k, IsIntL (piPow (-dd i) * (W' * Lc) i k * piPow (dd k)))
    {i j : Fin s} (hcol : ∀ k, j < k → k < i → ∀ t, t < dd k - dd j →
      coeffL (M k j - rowTarget W M k j) t = 0) :
    ∀ t, t < dd i - dd j → coeffL (rowTarget W' M i j - rowTarget W M i j) t = 0 := by
  have hX : ∀ k, k < i → IsIntL (piPow (-dd k) * (W * M) k j * piPow (dd j)) := by
    intro k hk
    rcases lt_trichotomy k j with h | rfl | h
    · rw [(hW.mul hM).1 k j h, mul_zero, zero_mul]
      exact isIntL_zero
    · rw [(hW.mul hM).2 k, mul_one, piPow_mul, neg_add_cancel, piPow_zero]
      exact isIntL_one
    · rw [mul_apply_rowTarget hW hM.1, isIntL_conj_iff]
      exact hcol k h hk
  have hWM : W' * M = (W' * Lc) * (W * M) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Lc, hLW, Matrix.one_mul]
  have hJu := hW'.mul hLc
  set J : Matrix (Fin s) (Fin s) (Laur D) := W' * Lc with hJd
  set X : Matrix (Fin s) (Fin s) (Laur D) := W * M with hXd
  set S : Laur D := ∑ k ∈ Finset.univ.filter (· < i), J i k * X k j with hS
  have hsum : (W' * M) i j = X i j + S := by
    rw [hWM, Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i), add_comm]
    congr 1
    rw [Finset.sum_eq_single i (fun k hk hki => ?_) (fun h => absurd
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) h), hJu.2 i, one_mul]
    have hk' := (Finset.mem_filter.mp hk).2
    rw [hJu.1 i k (lt_of_le_of_ne (not_lt.mp hk') (Ne.symm hki)), zero_mul]
  have hSi : IsIntL (piPow (-dd i) * S * piPow (dd j)) := by
    rw [hS, Finset.mul_sum, Finset.sum_mul]
    refine isIntL_sum _ fun k hk => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    have e : piPow (-dd i) * (J i k * X k j) * piPow (dd j) =
        (piPow (-dd i) * J i k * piPow (dd k)) * (piPow (-dd k) * X k j * piPow (dd j)) := by
      simp only [mul_assoc]
      rw [← mul_assoc (piPow (dd k)) (piPow (-dd k)), piPow_mul, add_neg_cancel, piPow_zero,
        one_mul]
    rw [e]
    exact isIntL_mul (hJ i k) (hX k hk')
  have key : IsIntL (piPow (-dd i) * ((W' * M) i j - X i j) * piPow (dd j)) := by
    rw [hsum, add_sub_cancel_left]
    exact hSi
  intro t ht
  have h := (isIntL_conj_iff _ (dd i) (dd j)).mp key t ht
  rw [hXd, mul_apply_rowTarget hW hM.1, mul_apply_rowTarget hW' hM.1, sub_sub_sub_cancel_left,
    coeffL_sub, sub_eq_zero] at h
  rw [coeffL_sub, sub_eq_zero]
  exact h.symm

/-- **Independence of the starting basis**: if `L° D_0` and `L°' D_0` are bases of the same lattice
with lower unitriangular inverses `W`, `W'`, and the entries above row `i` of column `j` of `M`
satisfy the column conditions for `W`, the prescribed parts `f_{ij}` for `W'` and for `W` agree
below the cutoff `d_i - d_j`. -/
theorem rowTarget_indep {W W' Lc Lc' M : Matrix (Fin s) (Fin s) (Laur D)} {dd : Fin s → ℤ}
    (hLW : Lc * W = 1) (hWL' : W' * Lc' = 1) (hLW' : Lc' * W' = 1) (hW : IsUnitri W)
    (hW' : IsUnitri W') (hLc : IsUnitri Lc) (hM : IsUnitri M)
    (hlat : latOf (Lc * diagonal fun i => piPow (dd i)) =
      latOf (Lc' * diagonal fun i => piPow (dd i)))
    {i j : Fin s} (hcol : ∀ k, j < k → k < i → ∀ t, t < dd k - dd j →
      coeffL (M k j - rowTarget W M k j) t = 0) :
    ∀ t, t < dd i - dd j → coeffL (rowTarget W' M i j - rowTarget W M i j) t = 0 := by
  have h := (latOf_eq_iff_isIntMat hWL' hLW' (hW'.mul hLc)).mp hlat
  change IsIntMat ((diagonal fun i => piPow ((-dd) i)) * (W' * Lc) *
    diagonal fun i => piPow (dd i)) at h
  refine rowTarget_sub_ord hLW hW hW' hLc hM (fun i k => ?_) hcol
  have := h i k
  simpa only [mul_diagonal, diagonal_mul, Pi.neg_apply] using this

/-- `f_{ij}` of the column conditions uses only the entries above row `i` of column `j`. -/
theorem rowTarget_congr {W M M' : Matrix (Fin s) (Fin s) (Laur D)} {i j : Fin s}
    (h : ∀ k, j ≤ k → k < i → M k j = M' k j) : rowTarget W M i j = rowTarget W M' i j := by
  rw [rowTarget, rowTarget]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2]

/-- `M` is **completed by the rule `C`** from the factor `W`: each entry below the diagonal is
`C (d_i - d_j) (earlier entries of the column) f_{ij}`. -/
def IsCompletedBy (C : ℤ → (Fin s → Laur D) → Laur D → Laur D) (W M : Matrix (Fin s) (Fin s)
    (Laur D)) (dd : Fin s → ℤ) : Prop :=
  IsUnitri M ∧ ∀ i j, j < i →
    M i j = C (dd i - dd j) (fun k => if k < i then M k j else 0) (rowTarget W M i j)

end Counting
