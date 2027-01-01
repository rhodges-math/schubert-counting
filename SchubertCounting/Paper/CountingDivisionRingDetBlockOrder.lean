module

public import SchubertCounting.Paper.CountingDivisionRingLeadingBlock

/-! # Determinant order after eliminating one nonzero pivot -/

@[expose] public section

namespace Counting
namespace LeadingBlock

open Matrix

variable {R : Type*} [Ring R] {n : ℕ}

/-- A one-pivot factorization from exact left and right multipliers. -/
theorem elimination_factor (a : R) (b c u v : Fin n → R) (A : Matrix (Fin n) (Fin n) R)
    (hb : ∀ j, a * u j = b j) (hc : ∀ i, v i * a = c i) :
    matrix a b c A = matrix 1 0 v 1 *
      matrix a 0 0 (Matrix.of fun i j => A i j - c i * u j) * matrix 1 u 0 1 := by
  let Z := Matrix.of fun i j => A i j - c i * u j
  have hLeft : matrix 1 0 v 1 * matrix a 0 0 Z = matrix a 0 c Z := by
    rw [mul]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      (simp only [zero_zero, zero_succ, succ_zero, succ_succ, Pi.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, one_mul, hc]; rfl)
  change matrix a b c A = matrix 1 0 v 1 * matrix a 0 0 Z * matrix 1 u 0 1
  rw [hLeft, mul]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · change a = a * 1 + ∑ k : Fin n, (0 : R) * 0
    simp
  · rename_i j
    change b j = a * u j + ∑ k : Fin n, (0 : R) * (1 : Matrix _ _ R) k j
    simp [hb]
  · rename_i i
    change c i = c i * 1 + ∑ k, Z i k * 0
    simp
  · rename_i i j
    change A i j = c i * u j + (Z * (1 : Matrix (Fin n) (Fin n) R)) i j
    rw [Matrix.mul_one]
    change A i j = c i * u j + (A i j - c i * u j)
    abel

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

private theorem detOrder_eq_tail_sum {m : ℕ} (ν : AddValuation D (WithTop Γ))
    {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ} (F : LowerBruhatForm A) :
    divisionRingDetOrder ν A.val = ↑(∑ i, val0 ν (F.upper.val i i)) := by
  rw [divisionRingDetOrder_eq_pivotSum ν A 1, divisionRingPivotSum, F.gaussianValues_one]
  apply WithTop.coe_inj.mpr
  exact Equiv.sum_comp F.perm.symm (fun i => val0 ν (F.upper.val i i))

/-- A nonzero scalar block contributes its value to the order of the remaining square. -/
theorem detOrder_diagonal (ν : AddValuation D (WithTop Γ)) {a : D} (ha : a ≠ 0)
    (A : Matrix (Fin n) (Fin n) D) :
    divisionRingDetOrder ν (matrix a 0 0 A) = ν a + divisionRingDetOrder ν A := by
  classical
  by_cases hA : IsUnit A
  · cases n with
    | zero =>
      have hA' : InUpperBorel A := ⟨fun i => i.elim0, fun i => i.elim0⟩
      rw [divisionRingDetOrder_upper_diag ν (upperBorel ha.isUnit 0 hA'),
        divisionRingDetOrder_empty]
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, zero_zero,
        add_zero, coe_val0 ν ha]
    | succ m =>
      obtain ⟨A, rfl⟩ := hA
      obtain ⟨F, _⟩ := exists_lowerBruhatForm_gaussian A
      have hprod :
          matrix a 0 0 A.val =
            matrix 1 0 0 F.lower.val * permBlock (fixedHeadPerm F.perm) *
                matrix a 0 0 F.upper.val := by
        rw [← perm, diagonal_mul, diagonal_mul, mul_one, one_mul]
        exact congrArg (fun X : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ =>
            matrix a 0 0 X.val) F.factor_eq
      rw [hprod, divisionRingDetOrder_mul, divisionRingDetOrder_mul,
        divisionRingDetOrder_lowerUni ν (lowerUni 0 F.lowerUni), divisionRingDetOrder_perm,
        divisionRingDetOrder_upper_diag ν (upperBorel ha.isUnit 0 F.upperBorel), zero_add, zero_add,
        Fin.sum_univ_succ, zero_zero, detOrder_eq_tail_sum ν F, WithTop.coe_add, coe_val0 ν ha]
      simp only [succ_succ]
  · have h := fun h => hA ((isUnit_diagonal_iff a A).mp h).2
    rw [(divisionRingDetOrder_eq_top_iff ν A).mpr hA,
      (divisionRingDetOrder_eq_top_iff ν (matrix a 0 0 A)).mpr h, WithTop.add_top]

/-- Clearing the first row and column adds the value of its pivot to the
determinant order of the Schur complement. -/
theorem detOrder_eliminate (ν : AddValuation D (WithTop Γ)) {a : D} (ha : a ≠ 0)
    (b c u v : Fin n → D) (A : Matrix (Fin n) (Fin n) D)
    (hb : ∀ j, a * u j = b j) (hc : ∀ i, v i * a = c i) :
    divisionRingDetOrder ν (matrix a b c A) =
      ν a + divisionRingDetOrder ν (Matrix.of fun i j => A i j - c i * u j) := by
  have hUpper : InUpperBorel (matrix (1 : D) u 0 1) := upperBorel isUnit_one u inUpperBorel_one
  rw [elimination_factor a b c u v A hb hc, divisionRingDetOrder_mul, divisionRingDetOrder_mul,
    divisionRingDetOrder_lowerUni ν (lowerUni v isLowerUni_one),
    divisionRingDetOrder_upper_diag ν hUpper, detOrder_diagonal ν ha, zero_add]
  have hdiag (i : Fin (n + 1)) : matrix (1 : D) u 0 1 i i = 1 := by
    cases i using Fin.cases
    · rfl
    · exact Matrix.one_apply_eq _
  simp only [hdiag, val0_one, Finset.sum_const_zero, WithTop.coe_zero, add_zero]

end LeadingBlock
end Counting
