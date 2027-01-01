module

public import SchubertCounting.Paper.CountingIncidenceOperator

/-!
# A supported incidence over a division ring

The free entries of the source matrix are the allowed lower positions. A
target with nonzero diagonal obtained by left and right chart products gives
a related pair of chart flags over a division ring.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix BruhatIntervals.TypeA

variable {n : ℕ} {z : Equiv.Perm (Fin n)}

section Ring

variable {R : Type*} [Ring R]

/-- The source matrix with the given entries in its allowed positions. -/
def supportedMatrix (s : AllowedPos z → R) : Matrix (Fin n) (Fin n) R := fun i j =>
  ∑ f : AllowedPos z, if f.1.row = i ∧ f.1.col = j then s f else 0

/-- Source entries above the diagonal vanish. -/
theorem supportedMatrix_lower (s : AllowedPos z → R) {i j : Fin n} (hij : i < j) :
    supportedMatrix s i j = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  rw [ite_eq_right_iff]
  rintro ⟨h₁, h₂⟩
  exact False.elim (hij.not_ge (h₂ ▸ h₁ ▸ f.1.col_le_row))

/-- The chart permutation conjugates the source into upper triangular form. -/
theorem supportedMatrix_perm_upper (s : AllowedPos z → R) {i j : Fin n} (hji : j < i) :
    supportedMatrix s (z i) (z j) = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  rw [ite_eq_right_iff]
  rintro ⟨h₁, h₂⟩
  have h := f.2
  rw [h₁, h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact False.elim (hji.not_ge h)

/-- The ordinary commutative source matrix is the same supported matrix. -/
theorem supportedMatrix_eq_spaceElem {A : Type*} [CommRing A] (s : AllowedPos z → A) :
    supportedMatrix s = spaceElem s := rfl

/-- Entry expansion of a source sandwiched between two matrices, with the multiplication
order retained. -/
theorem mul_supportedMatrix_mul_apply (X Y : Matrix (Fin n) (Fin n) R) (s : AllowedPos z → R)
    (i j : Fin n) :
    (X * supportedMatrix s * Y) i j =
      ∑ f : AllowedPos z, X i f.1.row * s f * Y f.1.col j := by
  classical
  have hX (k : Fin n) : (X * supportedMatrix s) i k =
      ∑ f : AllowedPos z, if f.1.col = k then X i f.1.row * s f else 0 := by
    simp only [Matrix.mul_apply, supportedMatrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hk : f.1.col = k
    · simp [hk, mul_ite]
    · simp [hk]
  rw [Matrix.mul_apply]
  simp only [hX, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Sandwiching a supported source between lower triangular matrices keeps it lower. -/
theorem sandwich_lower {X Y : Matrix (Fin n) (Fin n) R} (hX : IsLowerUni X)
    (hY : IsLowerUni Y) (s : AllowedPos z → R) {i j : Fin n} (hij : i < j) :
    (X * supportedMatrix s * Y) i j = 0 :=
  lower_mul (lower_mul hX.1 fun _ _ => supportedMatrix_lower s) hY.1 i j hij

end Ring

/-- A supported source with invertible target diagonal gives the upper Borel
transition between the chart flags. -/
theorem chart_relation_of_sandwich {K : Type*} [DivisionRing K] {a a' : Equiv.Perm (Fin n)}
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') (x y : ℕ → K) (s : AllowedPos z → K)
    {g : Matrix (Fin n) (Fin n) K}
    (hg : g = shearX a z x * supportedMatrix s * shearXInv a' z y)
    (hd : ∀ i, g i i ≠ 0) :
    ∃ b, InUpperBorel b ∧ g * chartMatrix a' z y = chartMatrix a z x * b := by
  let X := shearX a z x
  let Y := shearX a' z y
  let Yi := shearXInv a' z y
  let S := supportedMatrix s
  let b : Matrix (Fin n) (Fin n) K := fun i j => S (z i) (z j)
  have hx := isLowerUni_shearX ha x
  have hy := isLowerUni_shearXInv ha' y
  have hp : Yi * Y = 1 := shearXInv_mul_shearX _ _ _
  have hLower : ∀ i j, i < j → S i j = 0 := fun _ _ => supportedMatrix_lower s
  have hDiag (i : Fin n) : g i i = S i i := by
    rw [hg, lower_mul_diag (lower_mul hx.1 hLower) hy.1, lower_mul_diag hx.1 hLower,
      hx.2, hy.2, one_mul, mul_one]
  have hs : S * permBlock z = permBlock z * b := by
    ext i j
    rw [mul_permBlock_apply, permBlock_mul_apply]
    simp [b]
  refine ⟨b, ⟨fun _ _ => supportedMatrix_perm_upper s, fun k => ?_⟩, ?_⟩
  · exact isUnit_iff_ne_zero.mpr (by simpa [b, ← hDiag] using hd (z k))
  · rw [chartMatrix_eq ha', chartMatrix_eq ha, hg]
    change X * S * Yi * (Y * permBlock z) = X * permBlock z * b
    calc
      _ = X * S * (Yi * Y) * permBlock z := by simp only [Matrix.mul_assoc]
      _ = X * permBlock z * b := by
        rw [hp, Matrix.mul_one, Matrix.mul_assoc, hs, ← Matrix.mul_assoc]

end Counting.Incidence
