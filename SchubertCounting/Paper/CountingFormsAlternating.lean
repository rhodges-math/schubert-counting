module

public import SchubertCounting.Paper.CountingFormsTarget

/-!
# The entry form of the alternating tensor

`altForm_apply` is the entry form of the alternating tensor `π_g η = r₀(g η) g - g r₀(η g)`:
`(π_g η)_{ij} = ∑_{k,l} (sgn(k - i) + sgn(l - j)) g_{il} η_{lk} g_{kj}`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {α : Type*} [Ring α] {n : ℕ}

/-- `sgn(k - i)` for block indices `i, k`. -/
def sgnDiff (i k : Fin n) : ℤ := Int.sign ((k : ℕ) - (i : ℕ) : ℤ)

/-- `sgn(l - j) = -sgn(j - l)`. -/
theorem sgnDiff_swap (j l : Fin n) : sgnDiff j l = -sgnDiff l j := by
  rw [sgnDiff, sgnDiff, ← Int.sign_neg, neg_sub]

/-- `sgn(k - i) = 1` for `i < k`. -/
theorem sgnDiff_of_lt {i k : Fin n} (h : i < k) : sgnDiff i k = 1 :=
  Int.sign_eq_one_of_pos (by have : (i : ℕ) < k := h; omega)

/-- `sgn(k - i) = -1` for `k < i`. -/
theorem sgnDiff_of_gt {i k : Fin n} (h : k < i) : sgnDiff i k = -1 :=
  Int.sign_eq_neg_one_of_neg (by have : (k : ℕ) < i := h; omega)

/-- The entries of `r₀(M)`: `r₀(M)_{ik} = sgn(k - i) M_{ik}`. -/
theorem rzero_apply (M : Matrix (Fin n) (Fin n) α) (i k : Fin n) :
    rzero M i k = sgnDiff i k • M i k := by
  rw [rzero, Matrix.sub_apply, projGt_apply, projLt_apply]
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h, not_lt.mpr h.le, sgnDiff_of_lt h]
  · simp [sgnDiff]
  · simp [h, not_lt.mpr h.le, sgnDiff_of_gt h]

/-- The entry form of the alternating tensor:
`(π_g η)_{ij} = ∑_{k,l} (sgn(k - i) + sgn(l - j)) g_{il} η_{lk} g_{kj}`. -/
theorem altForm_apply (g η : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    altForm g η i j =
      ∑ k, ∑ l, (sgnDiff i k + sgnDiff j l) • (g i l * η l k * g k j) := by
  rw [altForm, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [rzero_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm (f := fun l k => sgnDiff l j • (g i l * (η l k * g k j))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_smul, sgnDiff_swap j l, neg_smul, ← sub_eq_add_neg, _root_.mul_assoc (g i l)]

end Counting
