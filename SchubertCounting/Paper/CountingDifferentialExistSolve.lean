module

public import SchubertCounting.Paper.CountingDifferentialExistLift

/-!
# Triangular algebra for the first-order solution (the differential identity)

Two facts used to solve the linearized system of the three charts in every lower direction:

* a right inverse of a block lower triangular matrix over a Dedekind-finite ring of blocks is
  lower triangular (`IsLowerTri.inv_lower`);
* conjugation by `P_{w₀}` exchanges upper and lower matrices (`isLowerTri_rev_conj_upper`,
  `isStrictUpper_rev_conj`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **The inverse of a lower triangular matrix is lower triangular** over a Dedekind-finite
ring of blocks: if `T` is block lower triangular and `T S = 1`, then `S` is block lower
triangular. -/
theorem IsLowerTri.inv_lower [IsDedekindFiniteMonoid Q] {T S : Matrix (Fin n) (Fin n) Q}
    (hT : IsLowerTri T) (h : T * S = 1) : IsLowerTri S := by
  have row : ∀ r c : Fin n, (∀ m : Fin n, m < r → S m c = 0) → T r r * S r c = (1 : Matrix
      (Fin n) (Fin n) Q) r c := by
    intro r c hm
    rw [← h, Matrix.mul_apply, Finset.sum_eq_single r]
    · intro m _ hmr
      rcases lt_or_gt_of_ne hmr with hlt | hgt
      · rw [hm m hlt, mul_zero]
      · rw [hT r m hgt, zero_mul]
    · simp
  have key : ∀ k, ∀ r : Fin n, r.val = k → ∀ c, r < c → S r c = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro r hr c hrc
      have hdiag : T r r * S r r = 1 := by
        rw [row r r fun m hm => ih m.val (hr ▸ hm) m rfl r hm, Matrix.one_apply_eq]
      have hc : T r r * S r c = 0 := by
        rw [row r c fun m hm => ih m.val (hr ▸ hm) m rfl c (hm.trans hrc),
          Matrix.one_apply_ne hrc.ne]
      calc S r c = S r r * T r r * S r c := by rw [mul_eq_one_symm hdiag, one_mul]
        _ = 0 := by rw [mul_assoc, hc, mul_zero]
  exact fun r c hrc => key r.val r rfl c hrc

/-- Conjugation by `P_{w₀}` carries upper matrices to lower matrices. -/
theorem isLowerTri_rev_conj_upper {M : Matrix (Fin n) (Fin n) Q} (hM : IsUpper M) :
    IsLowerTri (permBlock Fin.revPerm * M * permBlock Fin.revPerm) := fun r c hrc => by
  rw [permBlock_mul_mul_permBlock_apply]
  exact hM _ _ (by simpa [Fin.rev_lt_rev] using hrc)

/-- Conjugation by `P_{w₀}` carries strictly lower matrices to strictly upper matrices. -/
theorem isStrictUpper_rev_conj {M : Matrix (Fin n) (Fin n) Q} (hM : IsStrictLowerTri M) :
    IsStrictUpperTri (permBlock Fin.revPerm * M * permBlock Fin.revPerm) := fun r c hcr => by
  rw [permBlock_mul_mul_permBlock_apply]
  exact hM _ _ (by simpa [Fin.rev_le_rev] using hcr)

end Counting
