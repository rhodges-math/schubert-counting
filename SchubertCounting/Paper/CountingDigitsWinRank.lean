module

public import SchubertCounting.Paper.CountingDigitsWinLattice

/-!
# Inverse images of shift-stable subspaces and volumes

* `winVec_rMul`: on `E_l` only the first `2l` coefficients of an integral right multiplier act:
  `winVec (x o) = ∑_{n < 2l} N^n (winVec x) · o_n` with `N` the shift;
* `isRClosed_winPre`, `isWin_winPre`: the inverse image of a shift-stable subspace is right
  `𝒪`-closed and lies between `π^l𝒪^s` and `π^{-l}𝒪^s`;
* `finrank_winImg`: **the inverse image of a subspace of dimension `r` has volume `ls - r`**, i.e.
  a lattice `V` in the range with `vol V = v` has image of dimension `ls - v`. The proof uses the
  rank of truncations (`rank_truncMat_win`, a form of RANK's `rank_truncMat_add`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- `π^j𝒪^s` is right `𝒪`-closed. -/
theorem isRClosed_piLat (j : ℤ) : IsRClosed (piLat s j : Set (Fin s → Laur D)) :=
  isRClosed_latOf _

/-- Powers of the shift preserve a shift-stable subspace. -/
theorem shiftStable_pow {l : ℕ} {X : Submodule Dᵐᵒᵖ (Win D s l)} (hX : ShiftStable l X) (n : ℕ)
    {z : Win D s l} (hz : z ∈ X) :
    truncMat (2 * l) (diagonal fun _ : Fin s => (piPow n : Laur D)) *ᵥ z ∈ X := by
  induction n with
  | zero => simpa [piPow_zero, truncMat_one] using hz
  | succ n ih =>
    have e : (diagonal fun _ : Fin s => (piPow ((n + 1 : ℕ) : ℤ) : Laur D)) =
        diagonal (fun _ : Fin s => (piPow ((1 : ℕ) : ℤ) : Laur D)) *
          diagonal fun _ => piPow (n : ℤ) := by
      rw [diagonal_mul_diagonal]
      congr 1; funext _
      rw [piPow_mul]; push_cast; ring_nf
    rw [e, truncMat_mul (isIntMat_piPow_diag 1) (isIntMat_piPow_diag n), ← mulVec_mulVec]
    exact hX ⟨_, ih, by rw [mulVecRight_apply, winShift, Nat.cast_one]⟩

/-- **Only the first `2l` coefficients of an integral right multiplier act on `E_l`.** -/
theorem winVec_rMul {l : ℕ} {x : Fin s → Laur D} (hx : x ∈ piLat s (-l)) {o : Laur D}
    (ho : IsIntL o) : winVec l (rMul x o) = ∑ n : Fin (2 * l), MulOpposite.op (coeffL o n) •
      (truncMat (2 * l) (diagonal fun _ : Fin s => (piPow (n : ℕ) : Laur D)) *ᵥ winVec l x) := by
  rw [mem_piLat_iff_int, neg_neg] at hx
  ext ⟨i, t⟩
  simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  have h1 : winVec l (rMul x o) (i, t) = coeffL ((piPow l * x i) * o) t := by
    rw [winVec, truncVec, rMul, mul_assoc]
  rw [h1, coeffL_mul_trunc (hx i) ho t]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 := truncMat_diag_mulVec (D := D) (N := 2 * l) (fun _ : Fin s => (b : ℕ))
    (winVec l x) (i, t)
  rw [h2]
  split_ifs with h
  · rw [winVec, truncVec]
    simp only
    rw [Nat.cast_sub h]
  · rfl

/-- **The inverse image of a shift-stable subspace is right `𝒪`-closed.** -/
theorem isRClosed_winPre {l : ℕ} {X : Submodule Dᵐᵒᵖ (Win D s l)} (hX : ShiftStable l X) :
    IsRClosed (winPre l X) := by
  refine ⟨⟨(isRClosed_piLat _).1, by rw [winVec_zero]; exact X.zero_mem⟩,
    fun x hx y hy => ⟨(isRClosed_piLat _).2.1 _ hx.1 _ hy.1, ?_⟩,
    fun x hx o ho => ⟨(isRClosed_piLat _).2.2 _ hx.1 o ho, ?_⟩⟩
  · rw [winVec_add]; exact X.add_mem hx.2 hy.2
  · rw [winVec_rMul hx.1 ho]
    exact X.sum_mem fun n _ => X.smul_mem _ (shiftStable_pow hX n hx.2)

/-- **The inverse image of a subspace lies in the specified range.** -/
theorem isWin_winPre {l : ℕ} (X : Submodule Dᵐᵒᵖ (Win D s l)) : IsWin l (winPre l X) := by
  refine ⟨fun x hx => ?_, fun x hx => hx.1⟩
  have hx' : x ∈ piLat s (-l) :=
    mem_piLat.2 fun i t ht => mem_piLat.1 hx i t (by omega)
  have h0 : (0 : Fin s → Laur D) ∈ piLat s (-l) := (isRClosed_piLat _).1
  have := (winVec_eq_iff hx' h0).2 (by rwa [sub_zero])
  exact ⟨hx', by rw [this, winVec_zero]; exact X.zero_mem⟩

/-- An integral unit has, in each row, an entry with nonzero reduction. -/
theorem exists_redL_ne_zero {P P' : Matrix (Fin s) (Fin s) (Laur D)} (hP : IsIntMat P)
    (hP' : IsIntMat P') (h : P' * P = 1) (i : Fin s) : ∃ j, redL (P' i j) ≠ 0 := by
  by_contra hall
  simp only [not_exists, ne_eq, not_not] at hall
  have e := congrFun (congrFun (redMat_mul hP' hP) i) i
  rw [h] at e
  simp only [redMat, Matrix.map_apply, one_apply_eq, redL_one, Matrix.mul_apply, hall, zero_mul,
    Finset.sum_const_zero] at e
  exact one_ne_zero e

/-- If `π^N𝒪^s ⊆ latOf (P diag(π^{μ_i}) Q)` with `P`, `Q` units over `𝒪`, then every `μ_i ≤ N`. -/
theorem mu_le_of_piLat {M P Q : Matrix (Fin s) (Fin s) (Laur D)} {μ : Fin s → ℕ}
    (hP : IsIntUnit P) (hQ : IsIntUnit Q) (hM : M = P * diagonal (fun i => piPow (μ i)) * Q)
    {N : ℕ} (hN : piLat s N ⊆ latOf M) (i : Fin s) : μ i ≤ N := by
  obtain ⟨hPm, P', hP'm, -, hP'P⟩ := hP
  obtain ⟨j, hj⟩ := exists_redL_ne_zero hPm hP'm hP'P i
  have hx : Pi.single j (piPow (N : ℤ) : Laur D) ∈ piLat s N := by
    refine mem_piLat.2 fun c t ht => ?_
    by_cases hc : c = j
    · subst hc; rw [Pi.single_eq_same, coeffL_piPow]
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    · rw [Pi.single_eq_of_ne hc, coeffL_zero]
  obtain ⟨v, hv, hxv⟩ := hN hx
  have e : P' *ᵥ Pi.single j (piPow (N : ℤ) : Laur D) =
      diagonal (fun i => (piPow (μ i) : Laur D)) *ᵥ (Q *ᵥ v) := by
    rw [hxv, hM, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, hP'P, one_mul]
  have e' := congrArg (fun y => coeffL (y i) N) e
  simp only [mulVec_single_apply, mulVec_diagonal, coeffL_mul_piPow, coeffL_piPow_mul,
    sub_self] at e'
  by_contra hlt
  rw [isIntL_mulVec hQ.1 hv i _ (by omega)] at e'
  exact hj e'

/-- **The rank of the truncation** at level `N` of an integral square `M` of determinant order
`d` with `π^N𝒪^s ⊆ latOf M` is `sN - d`. -/
theorem rank_truncMat_win {M : Matrix (Fin s) (Fin s) (Laur D)} {d : ℤ} (hM : IsIntMat M)
    (h : IsOrdDet M d) (N : ℕ) (hN : piLat s N ⊆ latOf M) :
    (rightRank (truncMat N M) : ℤ) + d = s * N := by
  obtain ⟨P, Q, μ, hP, hQ, hMe, hsum⟩ := h.exists_nat hM
  have hle := mu_le_of_piLat hP hQ hMe hN
  have ht : truncMat N M = truncMat N P * truncMat N (diagonal fun i => (piPow (μ i) : Laur D)) *
      truncMat N Q := by
    rw [hMe, truncMat_mul (isIntMat_mul hP.1 (isIntMat_diag μ)) hQ.1,
      truncMat_mul hP.1 (isIntMat_diag μ)]
  have := rightRank_truncMat_diag (D := D) N μ hle
  rw [ht, rightRank_mul_isUnit (isUnit_truncMat hQ), rightRank_isUnit_mul (isUnit_truncMat hP),
    ← hsum]
  simpa using (by exact_mod_cast this : ((rightRank (truncMat N
    (diagonal fun i => (piPow (μ i) : Laur D))) : ℕ) : ℤ) + ((∑ i, μ i : ℕ) : ℤ) =
      ((Fintype.card (Fin s) * N : ℕ) : ℤ))

end Counting
