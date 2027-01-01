module

public import SchubertCounting.Paper.CountingFoldedShift
public import SchubertCounting.Paper.CountingRankRoundCycMem
public import Mathlib.LinearAlgebra.Vandermonde

/-! # A fixed Vandermonde conjugation gives cyclic diagonals -/

@[expose] public section

namespace Counting

open Matrix Fin.NatCast

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ}

/-- The Vandermonde matrix on the successive conjugates of the generator. -/
def foldedVandermonde (σ : L ≃ₐ[K] L) (α : L) : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  Matrix.vandermonde fun p => (σ ^ p.val) α

/-- Distinct conjugates give an invertible Vandermonde. -/
theorem foldedVandermonde_isUnit (σ : L ≃ₐ[K] L) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α)) :
    IsUnit (foldedVandermonde (m := m) σ α) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hα

/-- Advancing the exponent modulo the cycle advances the Frobenius conjugation. -/
theorem foldedCyclicPower_succ (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1)
    (q : Fin (m + 1)) : σ * σ ^ q.val = σ ^ (q + 1).val := by
  rw [Fin.val_add_one]
  split_ifs with hq
  · rw [hq, Fin.val_last, ← pow_succ', hσ, pow_zero]
  · rw [pow_succ']

private theorem foldedVandermonde_covariance (σ : L ≃ₐ[K] L) (α : L)
    (hσ : σ ^ (m + 1) = 1) :
    foldedShift (1 : L) * (foldedVandermonde σ α).map σ.toRingHom =
      foldedVandermonde (m := m) σ α := by
  refine Matrix.ext fun p j => ?_
  rw [foldedShift_mul_apply, ite_self, one_mul, Matrix.map_apply]
  have he := foldedCyclicPower_succ σ hσ (p - 1)
  rw [sub_add_cancel] at he
  change σ (((σ ^ (p - 1).val) α) ^ j.val) = ((σ ^ p.val) α) ^ j.val
  rw [map_pow, ← AlgEquiv.mul_apply, he]

/-- The padded matrix conjugated by the fixed Vandermonde. -/
noncomputable def foldedConjugate (σ : L ≃ₐ[K] L) (α : L)
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  foldedVandermonde σ α * Y.map (algebraMap K L) * Ring.inverse (foldedVandermonde σ α)

/-- The conjugated matrix is cyclically diagonal, with its first column giving the coefficients. -/
theorem foldedConjugate_eq_cycV1 (σ : L ≃ₐ[K] L) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (hσ : σ ^ (m + 1) = 1) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    foldedConjugate σ α Y = cycV1 σ (fun p => foldedConjugate σ α Y p 0) := by
  let P := foldedVandermonde (m := m) σ α
  let Q := foldedConjugate σ α Y
  let Y' := Y.map (algebraMap K L)
  let S := foldedShift (m := m) (1 : L)
  let φ := σ.toRingHom
  have hP : IsUnit P := foldedVandermonde_isUnit σ α hα
  have hSP : S * P.map φ = P := foldedVandermonde_covariance σ α hσ
  have hQ : Q * P = P * Y' := by
    change (P * Y' * Ring.inverse P) * P = P * Y'
    rw [mul_assoc, Ring.inverse_mul_cancel _ hP, mul_one]
  have hY : Y'.map φ = Y' := by ext i j; exact σ.commutes _
  have hCovMul : (S * Q.map φ) * P.map φ = (Q * S) * P.map φ := calc
    _ = S * (Q * P).map φ := by rw [mul_assoc, Matrix.map_mul]
    _ = S * (P * Y').map φ := by rw [hQ]
    _ = S * (P.map φ * Y') := by rw [Matrix.map_mul, hY]
    _ = P * Y' := by rw [← mul_assoc, hSP]
    _ = Q * P := hQ.symm
    _ = _ := by rw [mul_assoc, hSP]
  have hPm : IsUnit (P.map φ) := hP.map φ.mapMatrix
  have hCov : S * Q.map φ = Q * S := by
    have he := congrArg (fun M => M * Ring.inverse (P.map φ)) hCovMul
    simpa only [mul_assoc, Ring.mul_inverse_cancel _ hPm, mul_one] using he
  have hStep (p q : Fin (m + 1)) : Q (p + 1) (q + 1) = σ (Q p q) := by
    have he := congrFun (congrFun hCov (p + 1)) q
    dsimp only [S] at he
    rw [foldedShift_mul_apply, mul_foldedShift_apply, add_sub_cancel_right, Matrix.map_apply] at he
    change Q (p + 1) (q + 1) = φ (Q p q)
    simpa only [ite_self, one_mul, mul_one] using he.symm
  have hIter (j : ℕ) (p q : Fin (m + 1)) :
      Q (p + (j : Fin (m + 1))) (q + (j : Fin (m + 1))) = (σ ^ j) (Q p q) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, ← add_assoc, hStep, ih, pow_succ', AlgEquiv.mul_apply]
  refine Matrix.ext fun p q => ?_
  simpa only [Fin.cast_val_eq_self, sub_add_cancel, zero_add, cycV1] using hIter q.val (p - q) 0

end Counting
