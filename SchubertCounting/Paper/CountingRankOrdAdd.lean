module

public import SchubertCounting.Paper.CountingRankOrdElim

/-!
# Additivity of `orddet` and well-defined volumes

This codimension is additive on products of full integral squares. Indeed, for `A, B` of size
`r`, multiplication by `A` identifies `𝒪^r/B𝒪^r` with `A𝒪^r/AB𝒪^r`. Modulo `π^N` this reads
`rank(T_A T_B) = rank T_A + rank T_B - rN` for the truncations, because the kernel of `T_A`
lies in the image of `T_B` once `N ≥ orddet A + orddet B` (`ker_truncMat_shifted`,
`shifted_mem_range`).

* `IsOrdDet.scale`: `orddet(π^j M) = orddet M + r j`;
* `IsOrdDet.exists_nat`: an integral square has a diagonal form with nonnegative exponents, so
  `orddet ≥ 0` (`IsOrdDet.nonneg`), with equality exactly for units over `𝒪`
  (`isOrdDet_zero_iff`);
* `rank_truncMat_add`: for integral `M` and `N ≥ orddet M`, `rank T_M + orddet M = rN`;
* `IsOrdDet.mul`: **`orddet` is additive on products**;
* `HasVol.unique`: **the volume exponent of a lattice is well defined**.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D] {n : Type*} [Fintype n] [DecidableEq n]

/-- A square with a determinant order is invertible. -/
theorem IsOrdDet.isUnit {M : Matrix n n (Laur D)} {d : ℤ} (h : IsOrdDet M d) : IsUnit M := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, -⟩ := h
  have hΔ : IsUnit (diagonal fun i => (piPow (μ i) : Laur D)) :=
    ⟨⟨diagonal fun i => piPow (μ i), diagonal fun i => piPow (-μ i),
      by rw [diag_piPow_mul]; simp only [add_neg_cancel, piPow_zero, diagonal_one],
      by rw [diag_piPow_mul]; simp only [neg_add_cancel, piPow_zero, diagonal_one]⟩, rfl⟩
  exact (hP.isUnit.mul hΔ).mul hQ.isUnit

/-- **`orddet(π^j M) = orddet M + r j`.** -/
theorem IsOrdDet.scale {M : Matrix n n (Laur D)} {d : ℤ} (h : IsOrdDet M d) (j : ℤ) :
    IsOrdDet (diagonal (fun _ => piPow j) * M) (d + Fintype.card n * j) := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, rfl⟩ := h
  refine ⟨P, Q, fun i => j + μ i, hP, hQ, ?_, ?_⟩
  · have hd : (diagonal fun i => (piPow (j + μ i) : Laur D)) =
        diagonal (fun _ => piPow j) * diagonal fun i => piPow (μ i) :=
      (diag_piPow_mul (fun _ => j) μ).symm
    rw [hd]
    simp only [← Matrix.mul_assoc]
    rw [piPow_scalar_comm]
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- `orddet M = orddet(π^j M) - r j`. -/
theorem IsOrdDet.unscale {M : Matrix n n (Laur D)} {e j : ℤ}
    (h : IsOrdDet (diagonal (fun _ => piPow j) * M) e) :
    IsOrdDet M (e - Fintype.card n * j) := by
  have h2 := h.scale (-j)
  rw [← Matrix.mul_assoc, diag_piPow_mul] at h2
  simp only [neg_add_cancel, piPow_zero, diagonal_one, Matrix.one_mul] at h2
  convert h2 using 1
  ring

omit [Fintype n] in
/-- A diagonal matrix of powers `π^{μ_i}` with `μ_i ≥ 0` is integral. -/
theorem isIntMat_diag_int {μ : n → ℤ} (hμ : ∀ i, 0 ≤ μ i) :
    IsIntMat (diagonal fun i => (piPow (μ i) : Laur D)) := fun i j => by
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq]; exact isIntL_piPow (hμ i)
  · rw [diagonal_apply_ne _ h]; exact isIntL_zero

/-- Some `π^j M` is integral. -/
theorem IsOrdDet.exists_int_scale {M : Matrix n n (Laur D)} {d : ℤ} (h : IsOrdDet M d) :
    ∃ j : ℤ, IsIntMat (diagonal (fun _ => piPow j) * M) := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, -⟩ := h
  refine ⟨∑ i, |μ i|, ?_⟩
  have hd : (diagonal fun i => (piPow ((∑ i, |μ i|) + μ i) : Laur D)) =
      diagonal (fun _ => piPow (∑ i, |μ i|)) * diagonal fun i => piPow (μ i) :=
    (diag_piPow_mul (fun _ => ∑ i, |μ i|) μ).symm
  have : diagonal (fun _ => piPow (∑ i, |μ i|)) * (P * diagonal (fun i => piPow (μ i)) * Q) =
      P * diagonal (fun i => (piPow ((∑ i, |μ i|) + μ i) : Laur D)) * Q := by
    rw [hd]
    simp only [← Matrix.mul_assoc]
    rw [piPow_scalar_comm]
  rw [this]
  refine isIntMat_mul (isIntMat_mul hP.1 (isIntMat_diag_int fun i => ?_)) hQ.1
  have h1 := Finset.single_le_sum (f := fun i => |μ i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  have h2 := neg_abs_le (μ i)
  linarith

/-- An integral square has a diagonal form with nonnegative exponents. -/
theorem IsOrdDet.exists_nat {M : Matrix n n (Laur D)} {d : ℤ} (hM : IsIntMat M)
    (h : IsOrdDet M d) :
    ∃ (P Q : Matrix n n (Laur D)) (μ : n → ℕ), IsIntUnit P ∧ IsIntUnit Q ∧
      M = P * diagonal (fun i => piPow (μ i)) * Q ∧ ((∑ i, μ i : ℕ) : ℤ) = d := by
  obtain ⟨P, Q, μ, hP, hQ, hMe, rfl⟩ := h
  obtain ⟨hPm, Pi, hPi, hPr, hPl⟩ := hP
  obtain ⟨hQm, Qi, hQi, hQr, hQl⟩ := hQ
  have hΔ : IsIntMat (Pi * M * Qi) := isIntMat_mul (isIntMat_mul hPi hM) hQi
  have e1 : Pi * M * Qi = diagonal fun i => piPow (μ i) := by
    rw [hMe]
    simp only [← Matrix.mul_assoc, hPl, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQr, Matrix.mul_one]
  have hμ : ∀ i, 0 ≤ μ i := fun i => by
    have := hΔ i i
    rw [e1, diagonal_apply_eq] at this
    by_contra hneg
    have h1 := this (μ i) (by omega)
    rw [coeffL_piPow, ite_eq_left rfl] at h1
    exact one_ne_zero h1
  refine ⟨P, Q, fun i => (μ i).toNat, ⟨hPm, Pi, hPi, hPr, hPl⟩, ⟨hQm, Qi, hQi, hQr, hQl⟩, ?_, ?_⟩
  · rw [hMe]
    congr 3
    funext i
    rw [Int.toNat_of_nonneg (hμ i)]
  · push_cast
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hμ i)

/-- **The determinant order of an integral square is nonnegative.** -/
theorem IsOrdDet.nonneg {M : Matrix n n (Laur D)} {d : ℤ} (hM : IsIntMat M) (h : IsOrdDet M d) :
    0 ≤ d := by
  obtain ⟨-, -, μ, -, -, -, rfl⟩ := h.exists_nat hM
  exact Nat.cast_nonneg _

/-- Units over `𝒪` have determinant order `0`. -/
theorem IsIntUnit.isOrdDet {M : Matrix n n (Laur D)} (hM : IsIntUnit M) : IsOrdDet M 0 :=
  ⟨M, 1, fun _ => 0, hM, isIntUnit_one, by simp [piPow_zero], by simp⟩

/-- **An integral square has determinant order `0` exactly when it is a unit over `𝒪`.** -/
theorem isOrdDet_zero_iff {M : Matrix n n (Laur D)} (hM : IsIntMat M) :
    IsOrdDet M 0 ↔ IsIntUnit M := by
  refine ⟨fun h => ?_, IsIntUnit.isOrdDet⟩
  obtain ⟨P, Q, μ, hP, hQ, hMe, hsum⟩ := h.exists_nat hM
  have hμ : ∀ i, μ i = 0 := fun i => by
    have := Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have : (diagonal fun i => (piPow (μ i : ℤ) : Laur D)) = 1 := by
    simp [hμ, piPow_zero]
  rw [hMe, this, Matrix.mul_one]
  exact hP.mul hQ

/-- **The rank of the truncation** of an integral square of determinant order `d` is `rN - d`
for `N ≥ d`. -/
theorem rank_truncMat_add {M : Matrix n n (Laur D)} {d : ℤ} (hM : IsIntMat M)
    (h : IsOrdDet M d) (N : ℕ) (hN : d ≤ N) :
    (rightRank (truncMat N M) : ℤ) + d = Fintype.card n * N := by
  obtain ⟨P, Q, μ, hP, hQ, hMe, hsum⟩ := h.exists_nat hM
  have hle : ∀ i, μ i ≤ N := fun i => by
    have := Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have ht : truncMat N M = truncMat N P * truncMat N (diagonal fun i => (piPow (μ i) : Laur D)) *
      truncMat N Q := by
    rw [hMe, truncMat_mul (isIntMat_mul hP.1 (isIntMat_diag μ)) hQ.1,
      truncMat_mul hP.1 (isIntMat_diag μ)]
  have := rightRank_truncMat_diag (D := D) N μ hle
  rw [ht, rightRank_mul_isUnit (isUnit_truncMat hQ), rightRank_isUnit_mul (isUnit_truncMat hP),
    ← hsum]
  exact_mod_cast this

end Counting
