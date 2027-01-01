module

public import SchubertCounting.Paper.CountingFoldedKernel
public import SchubertCounting.Paper.CountingRankSecondBound
public import SchubertCounting.SkewFields.OrderChange

/-! # The determinant order forces the cyclic rank gap -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields
open scoped Function

variable {D n : Type*} [DivisionRing D] [Fintype n] [DecidableEq n]

private def foldedHomPow {R : Type*} [Semiring R] (f : R →+* R) : ℕ → R →+* R
  | 0 => RingHom.id R
  | j + 1 => f.comp (foldedHomPow f j)

private theorem foldedHomPow_coeff (ρ : D →+* D) (j : ℕ) (x : Laur D) (d : ℤ) :
    coeffL (foldedHomPow (mapL ρ) j x) d = (ρ^[j]) (coeffL x d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [foldedHomPow, RingHom.comp_apply, coeffL_mapL, ih, Function.iterate_succ_apply']

private noncomputable def foldedSemilinearProduct (ρ : D →+* D) (C : Matrix n n (Laur D)) :
    ℕ → Matrix n n (Laur D)
  | 0 => 1
  | j + 1 => C * (foldedSemilinearProduct ρ C j).map (mapL ρ)

private theorem foldedProduct_ord (ρ : D →+* D) {C : Matrix n n (Laur D)} {c : ℤ}
    (hC : IsOrdDet C c) (j : ℕ) :
    IsOrdDet (foldedSemilinearProduct ρ C j) ((j : ℤ) * c) := by
  induction j with
  | zero => simpa [foldedSemilinearProduct] using (isIntUnit_one (D := D) (n := n)).isOrdDet
  | succ j ih =>
    rw [foldedSemilinearProduct]
    convert hC.mul (ih.mapL (φ := ρ)) using 1
    push_cast
    ring

private theorem foldedIterate_action {r : ℕ} (ρ : D →+* D)
    (J : Matrix n n (Laur D)) (X : Matrix n (Fin r) (Laur D))
    (C : Matrix (Fin r) (Fin r) (Laur D)) (hJ : J.map (mapL ρ) = J)
    (hXC : J * X.map (mapL ρ) = X * C) (j : ℕ) :
    J ^ j * X.map (foldedHomPow (mapL ρ) j) = X * foldedSemilinearProduct ρ C j := by
  have hP (i : ℕ) : (J ^ i).map (mapL ρ) = J ^ i := by
    induction i with
    | zero => rw [pow_zero, Matrix.map_one _ (map_zero _) (map_one _)]
    | succ i ih => rw [pow_succ, Matrix.map_mul, ih, hJ]
  induction j with
  | zero =>
    rw [pow_zero, Matrix.one_mul, foldedSemilinearProduct, Matrix.mul_one]
    rfl
  | succ j ih =>
    calc
      _ = J * (J ^ j * X.map (foldedHomPow (mapL ρ) j)).map (mapL ρ) := by
        rw [Matrix.map_mul, hP, pow_succ', Matrix.mul_assoc]
        rfl
      _ = X * foldedSemilinearProduct ρ C (j + 1) := by
        rw [ih, Matrix.map_mul, ← Matrix.mul_assoc, hXC, Matrix.mul_assoc,
          foldedSemilinearProduct]

private theorem foldedProduct_isUnit_first (ρ : D →+* D) {C : Matrix n n (Laur D)} {h : ℕ}
    (hh : 0 < h) (hFull : IsUnit (foldedSemilinearProduct ρ C h)) : IsUnit C := by
  have he : h - 1 + 1 = h := by omega
  let Q := (foldedSemilinearProduct ρ C (h - 1)).map (mapL ρ)
  have hU : IsUnit (C * Q) := by
    change IsUnit (foldedSemilinearProduct ρ C (h - 1 + 1))
    rwa [he]
  have hNull := (isUnit_iff_rightNullity_eq_zero _).mp hU
  have hR := rightRank_add_rightNullity (C * Q)
  have hMono := rightRank_mul_le C Q
  have hC := rightRank_add_rightNullity C
  exact (isUnit_iff_rightNullity_eq_zero _).mpr (by omega)

/-- When the cyclic action has hth power equal to the uniformizer, the right nullity
of the covariant matrix is a multiple of the cycle length. -/
theorem foldedNullity_dvd (ρ : D →+* D) (B J : Matrix n n (Laur D)) (h : ℕ)
    (hh : 0 < h) (hρ : (ρ^[h]) = id) (hJ : J.map (mapL ρ) = J)
    (hJh : J ^ h = diagonal fun _ => piPow 1) (hB : B * J = J * B.map (mapL ρ)) :
    h ∣ rightNullity B := by
  obtain ⟨X, C, hX, hXC⟩ := foldedKernel_intertwiner ρ B J hB
  let Z : Matrix (Fin (rightNullity B)) (Fin (rightNullity B)) (Laur D) := diagonal fun _ => piPow 1
  have hId : foldedHomPow (mapL ρ) h = RingHom.id (Laur D) := by
    apply RingHom.ext
    intro x
    refine laur_ext fun d => ?_
    change coeffL (foldedHomPow (mapL ρ) h x) d = coeffL x d
    rw [foldedHomPow_coeff, hρ]
    rfl
  have hXh : X.map (foldedHomPow (mapL ρ) h) = X := by
    rw [hId]
    rfl
  have hp := foldedIterate_action ρ J X C hJ hXC h
  rw [hJh, hXh] at hp
  have hComm : (diagonal (fun _ => piPow 1) : Matrix n n (Laur D)) * X = X * Z := by
    refine Matrix.ext fun i j => ?_
    dsimp only [Z]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact piPow_comm 1 _
  rw [hComm] at hp
  have hEq : foldedSemilinearProduct ρ C h = Z := by
    apply matrix_eq_of_mulVec
    intro v
    apply hX
    simp only [mulVecRight_apply, Matrix.mulVec_mulVec, ← hp]
  have hZo : IsOrdDet Z (rightNullity B : ℤ) :=
    ⟨1, 1, fun _ => 1, isIntUnit_one, isIntUnit_one, by simp [Z], by simp⟩
  have hFull : IsUnit (foldedSemilinearProduct ρ C h) := by rw [hEq]; exact hZo.isUnit
  obtain ⟨c, hc⟩ := exists_isOrdDet (foldedProduct_isUnit_first ρ hh hFull)
  have ho : IsOrdDet Z ((h : ℤ) * c) := by
    rw [← hEq]
    exact foldedProduct_ord ρ hc h
  apply Int.natCast_dvd_natCast.mp
  exact ⟨c, (isOrdDet_unique ho hZo).symm⟩

/-- A covariant matrix with nullity strictly smaller than the cycle length is invertible. -/
theorem foldedWrap_full_of_rank_gap (ρ : D →+* D) (B J : Matrix n n (Laur D)) (h : ℕ)
    (hr : rightNullity B < h) (hρ : (ρ^[h]) = id) (hJ : J.map (mapL ρ) = J)
    (hJh : J ^ h = diagonal fun _ => piPow 1) (hB : B * J = J * B.map (mapL ρ)) :
    IsUnit B := by
  apply (isUnit_iff_rightNullity_eq_zero _).mpr
  have hd := foldedNullity_dvd ρ B J h ((Nat.zero_le _).trans_lt hr) hρ hJ hJh hB
  by_contra hz
  exact (Nat.not_le_of_lt hr) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)

end Counting
