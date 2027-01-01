module

public import SchubertCounting.Paper.CountingRankRoundCyclic

/-! # The cyclic shift with a variable wrap -/

@[expose] public section

namespace Counting

open Matrix Fin.NatCast

variable {R : Type*} [Semiring R] {m : ℕ}

/-- The cyclic shift, using the scalar on the edge from the last index to the first. -/
def foldedShift (z : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun p q => if p = q + 1 then (if q = Fin.last m then z else 1) else 0

/-- Left multiplication by the shift pulls back the row index by one step. -/
theorem foldedShift_mul_apply {ι : Type*} (z : R)
    (A : Matrix (Fin (m + 1)) ι R) (p : Fin (m + 1)) (q : ι) :
    ((foldedShift (m := m) z) * A : Matrix (Fin (m + 1)) ι R) p q = (if p = 0 then z else 1) *
        A (p - 1) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p - 1)]
  · simp [foldedShift, sub_one_eq_last_iff]
  · intro i _ hi
    have hp : p ≠ i + 1 := fun h => hi (by rw [h, add_sub_cancel_right])
    simp [foldedShift, hp]
  · simp

/-- Right multiplication by the shift advances the column index by one step. -/
theorem mul_foldedShift_apply {ι : Type*} (z : R)
    (A : Matrix ι (Fin (m + 1)) R) (p : ι) (q : Fin (m + 1)) :
    (A * foldedShift (m := m) z : Matrix ι (Fin (m + 1)) R) p q = A p (q + 1) *
        (if q = Fin.last m then z else 1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q + 1)]
  · simp [foldedShift]
  · intro i _ hi
    simp [foldedShift, hi]
  · simp

private theorem foldedShift_mulVec (z : R) (v : Fin (m + 1) → R) (p : Fin (m + 1)) :
    (foldedShift z *ᵥ v) p = (if p = 0 then z else 1) * v (p - 1) := by
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] using
    foldedShift_mul_apply z (Matrix.of fun i (_ : Unit) => v i) p ()

private theorem foldedShift_pow_apply (z : R) (v : Fin (m + 1) → R) {j : ℕ}
    (hj : j ≤ m + 1) (p : Fin (m + 1)) :
    ((foldedShift z) ^ j *ᵥ v) p = (if p.val < j then z else 1) * v (p - (j : Fin (m + 1))) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, foldedShift_mulVec, ih (by omega)]
    have hidx : p - 1 - (j : Fin (m + 1)) = p - ((j + 1 : ℕ) : Fin (m + 1)) := by
      rw [Nat.cast_add, Nat.cast_one, sub_sub, add_comm 1]
    rw [hidx]
    by_cases hp : p = 0
    · have he : (p - 1).val = m := by rw [(sub_one_eq_last_iff p).mpr hp, Fin.val_last]
      have hPm : ¬ (p - 1).val < j := by omega
      have hPj : p.val < j + 1 := by rw [hp, Fin.val_zero]; omega
      rw [ite_eq_right hPm, ite_eq_left hPj, ite_eq_left hp, one_mul]
    · have he : (p - 1).val = p.val - 1 := by rw [Fin.coe_sub_one]; simp [hp]
      have hPos : 0 < p.val := Nat.pos_of_ne_zero fun h => hp (Fin.ext h)
      have hIff : (p - 1).val < j ↔ p.val < j + 1 := by omega
      simp only [hp, ite_false, one_mul, hIff]

/-- A full cycle of the shift multiplies every component by the wrap scalar. -/
theorem foldedShift_pow_cycle (z : R) :
    (foldedShift (m := m) z) ^ (m + 1) = diagonal fun _ => z := by
  refine Matrix.ext fun i j => ?_
  have he := foldedShift_pow_apply z (Pi.single j 1 : Fin (m + 1) → R) le_rfl i
  rw [ite_eq_left i.isLt, Fin.natCast_self, sub_zero] at he
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, eq_comm] using he

variable {R' : Type*} [Semiring R']

/-- Mapping scalars sends the cyclic shift to the shift with mapped wrap. -/
theorem foldedShift_map (φ : R →+* R') (z : R) :
    (foldedShift (m := m) z).map φ = foldedShift (φ z) := by
  refine Matrix.ext fun i j => ?_
  simp [foldedShift, apply_ite φ]

end Counting
