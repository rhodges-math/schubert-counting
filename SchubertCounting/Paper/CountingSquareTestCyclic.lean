module

public import SchubertCounting.Paper.CountingFoldedWrapped
public import Mathlib.FieldTheory.RatFunc.Basic

/-! # The cyclic shift and Frobenius-twisted diagonals

For a field extension `L/K` with an automorphism `σ` of order dividing `h = m + 1`, the cyclic
shift `J_z = foldedShift z` acts by `J_z e_i = e_{i+1}` for `i < h` and `J_z e_h = z e_1`.

* `foldedShift_pow_cycle`: `J_z^h = z Id_h`;
* `sqShift_pow_apply`: the entries of `J_z^j` for `j < h` lie in `{0, 1, z}`;
* `sqDiag σ v = diag(v, σ v, …, σ^{h-1} v)` and `sqDiag_conj` is the conjugation rule
  `J_z⁻¹ diag_σ(v) J_z = diag_σ(σ v) = σ(diag_σ(v))`;
* `sqCyclicSum_apply`: the entries of `∑_j diag_σ(v_j) J_z^j`.
-/

@[expose] public section

namespace Counting

open Matrix Fin.NatCast

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ}

section Shift

variable {R : Type*} [Semiring R]

/-- The entries of a power `J_z^j` with `j < h`: the only nonzero entries lie on the `j`-th
cyclic diagonal, and they equal `z` exactly above the main diagonal. -/
theorem sqShift_pow_apply (z : R) {j : ℕ} (hj : j ≤ m) (p q : Fin (m + 1)) :
    ((foldedShift (m := m) z) ^ j) p q =
      if p = q + (j : Fin (m + 1)) then (if p < q then z else 1) else 0 := by
  induction j generalizing p with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, add_zero, Matrix.one_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  | succ j ih =>
    rw [pow_succ', foldedShift_mul_apply, ih (p := p - 1) (by omega)]
    have e : (p - 1 = q + (j : Fin (m + 1))) ↔ p = q + ((j + 1 : ℕ) : Fin (m + 1)) := by
      rw [sub_eq_iff_eq_add, Nat.cast_succ, add_assoc]
    by_cases hp : p = q + ((j + 1 : ℕ) : Fin (m + 1))
    · rw [ite_eq_left (e.mpr hp), ite_eq_left hp]
      have hj1 : ((j + 1 : ℕ) : Fin (m + 1)).val = j + 1 := Fin.val_cast_of_lt (by omega)
      have hv : p.val = if m + 1 ≤ q.val + (j + 1) then q.val + (j + 1) - (m + 1)
          else q.val + (j + 1) := by
        rw [hp, Fin.val_add_eq_ite, hj1]
      have hq := q.isLt
      have hp1 : (p - 1).val = if p = 0 then m else p.val - 1 := Fin.coe_sub_one p
      have h0 : p = 0 ↔ p.val = 0 := Fin.ext_iff
      simp only [Fin.lt_def, h0] at hp1 ⊢
      split_ifs at hv hp1 ⊢ <;> first | omega | simp
    · rw [ite_eq_right (fun h => hp (e.mp h)), ite_eq_right hp, mul_zero]

end Shift

/-- A nonzero wrap gives an invertible cyclic shift. -/
theorem sqShift_isUnit {R : Type*} [DivisionRing R] {z : R} (hz : z ≠ 0) :
    IsUnit (foldedShift (m := m) z) := by
  apply (isUnit_pow_iff (Nat.succ_ne_zero m)).mp
  rw [foldedShift_pow_cycle]
  exact hz.isUnit.map (Matrix.scalar (Fin (m + 1)))

/-- The Frobenius-twisted diagonal matrix `diag_σ(v) = diag(v, σ v, …, σ^{h-1} v)`. -/
def sqDiag (σ : L ≃ₐ[K] L) (v : L) : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  diagonal fun p => (σ ^ p.val) v

section Conj

variable {R : Type*} [CommRing R]

/-- The multiplicative form of the conjugation rule: `diag_σ(v) J_z = J_z diag_σ(σ v)`. -/
theorem sqDiag_mul_shift (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (φ : L →+* R) (z : R)
    (v : L) :
    (sqDiag (m := m) σ v).map φ * foldedShift z = foldedShift z * (sqDiag σ (σ v)).map φ := by
  refine Matrix.ext fun p q => ?_
  rw [mul_foldedShift_apply, foldedShift_mul_apply]
  simp only [sqDiag, Matrix.map_apply, diagonal_apply]
  by_cases hp : p = q + 1
  · subst hp
    have he : (σ ^ (q.val)) (σ v) = (σ ^ (q + 1).val) v := by
      rw [← foldedCyclicPower_succ σ hσ q, ← AlgEquiv.mul_apply, ← pow_succ, pow_succ']
    rw [ite_eq_left rfl, add_sub_cancel_right, ite_eq_left rfl, he]
    by_cases hq : q = Fin.last m
    · have h0 : q + 1 = 0 := by rw [hq, Fin.last_add_one]
      rw [ite_eq_left hq, ite_eq_left h0, mul_comm]
    · have h0 : q + 1 ≠ 0 := fun h => hq (by rwa [← Fin.last_add_one, add_left_inj] at h)
      rw [ite_eq_right hq, ite_eq_right h0, mul_one, one_mul]
  · have hp' : ¬ p - 1 = q := fun h => hp (by rw [← h, sub_add_cancel])
    simp [hp, hp']

/-- Conjugation by `J_z` advances the twisted diagonal by one Frobenius step,
`J_z⁻¹ diag_σ(v) J_z = diag_σ(σ v) = σ(diag_σ(v))`, for a nonzero wrap over a field. -/
theorem sqDiag_conj {R : Type*} [Field R] (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1)
    (φ : L →+* R) {z : R} (hz : z ≠ 0) (v : L) :
    (foldedShift (m := m) z)⁻¹ * (sqDiag σ v).map φ * foldedShift z =
        (sqDiag σ (σ v)).map φ ∧
      sqDiag (m := m) σ (σ v) = (sqDiag σ v).map σ := by
  have hJ : IsUnit (foldedShift (m := m) z).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact sqShift_isUnit hz
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, sqDiag_mul_shift σ hσ φ z v, ← mul_assoc, Matrix.nonsing_inv_mul _ hJ,
      Matrix.one_mul]
  · refine Matrix.ext fun p q => ?_
    simp only [sqDiag, Matrix.map_apply, diagonal_apply]
    split_ifs
    · rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_succ, ← pow_succ']
    · exact (map_zero σ).symm

end Conj

end Counting
