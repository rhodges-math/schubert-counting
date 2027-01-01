module

public import SchubertCounting.Paper.CountingRankOrdElim

/-!
# Gaussian elimination inside a division subring (for evaluation at generic matrices)

The proof of evaluation at generic matrices includes the Gaussian eliminations: the pivoting
uses only the entries of the square, their inverses, central powers of `π` and permutations. Hence
for a division subring `S` of `D((π))` containing `π`, an invertible square with entries in `S` is
`P diag(π^{μ_i}) Q` with `P`, `Q` units over `𝒪` whose entries and whose inverses' entries lie
in `S` (`Counting.exists_diag_mem`, `Counting.exists_isOrdDet_mem`). This repeats
`Counting.exists_diag_fin` while recording membership in `S`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] (S : Subfield (Laur D))

/-- A unit over `𝒪` with all entries, and all entries of an inverse, in `S`. -/
def IsIntUnitIn {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n (Laur D)) : Prop :=
  IsIntMat P ∧ (∀ i j, P i j ∈ S) ∧ ∃ P' : Matrix n n (Laur D), IsIntMat P' ∧
    (∀ i j, P' i j ∈ S) ∧ P * P' = 1 ∧ P' * P = 1

variable {S}

/-- Units over `𝒪` inside `S` are units over `𝒪`. -/
theorem IsIntUnitIn.isIntUnit {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n (Laur D)}
    (h : IsIntUnitIn S P) : IsIntUnit P := by
  obtain ⟨h1, -, P', h2, -, h3, h4⟩ := h
  exact ⟨h1, P', h2, h3, h4⟩

/-- All powers of `π` lie in a division subring containing `π`. -/
theorem piPow_mem (hπ : piPow 1 ∈ S) (j : ℤ) : (piPow j : Laur D) ∈ S := by
  induction j using Int.induction_on with
  | zero => rw [piPow_zero]; exact S.one_mem
  | succ i ih => rw [← piPow_mul]; exact S.mul_mem ih hπ
  | pred i ih =>
    have hinv : (piPow 1 : Laur D)⁻¹ = piPow (-1) :=
      inv_eq_of_mul_eq_one_right (by rw [piPow_mul, add_neg_cancel, piPow_zero])
    have h : (piPow (-(i : ℤ) - 1) : Laur D) = piPow (-(i : ℤ)) * (piPow 1)⁻¹ := by
      rw [hinv, piPow_mul, sub_eq_add_neg]
    rw [h]
    exact S.mul_mem ih (S.inv_mem hπ)

/-- The identity is a unit over `𝒪` inside `S`. -/
theorem isIntUnitIn_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsIntUnitIn S (1 : Matrix n n (Laur D)) := by
  have hm : ∀ i j, (1 : Matrix n n (Laur D)) i j ∈ S := fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  exact ⟨isIntMat_one, hm, 1, isIntMat_one, hm, Matrix.mul_one _, Matrix.mul_one _⟩

/-- Units over `𝒪` inside `S` are closed under products. -/
theorem IsIntUnitIn.mul {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n (Laur D)}
    (hP : IsIntUnitIn S P) (hQ : IsIntUnitIn S Q) : IsIntUnitIn S (P * Q) := by
  obtain ⟨hPi, hPS, P', hP'i, hP'S, h1, h2⟩ := hP
  obtain ⟨hQi, hQS, Q', hQ'i, hQ'S, h3, h4⟩ := hQ
  have hmem : ∀ {A B : Matrix n n (Laur D)}, (∀ i j, A i j ∈ S) → (∀ i j, B i j ∈ S) →
      ∀ i j, (A * B) i j ∈ S := fun hA hB i j => by
    rw [Matrix.mul_apply]
    exact sum_mem fun c _ => S.mul_mem (hA i c) (hB c j)
  have hu := (IsIntUnit.mul ⟨hPi, P', hP'i, h1, h2⟩ ⟨hQi, Q', hQ'i, h3, h4⟩)
  refine ⟨hu.1, hmem hPS hQS, Q' * P', ?_, hmem hQ'S hP'S, ?_, ?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    exact isIntL_sum _ fun c _ => isIntL_mul (hQ'i i c) (hP'i c j)
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h3, Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', h2, Matrix.one_mul, h4]

/-- Permutation matrices are units over `𝒪` inside `S`. -/
theorem isIntUnitIn_permMat {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    IsIntUnitIn S (permMat (D := D) σ) := by
  obtain ⟨h1, P', h2, h3, h4⟩ := isIntUnit_permMat (D := D) σ
  have hm : ∀ τ : Equiv.Perm n, ∀ i j, permMat (D := D) τ i j ∈ S := fun τ i j => by
    simp only [permMat]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  refine ⟨h1, hm σ, permMat σ.symm, (isIntUnit_permMat σ.symm).1, hm σ.symm, ?_, ?_⟩ <;>
  · refine Matrix.ext fun i j => ?_
    rw [permMat_mul]
    simp [permMat, Matrix.one_apply]

end Counting
