module

public import SchubertCounting.Paper.CountingProbePairCodeAgreeY

/-!
# The coded update of the second list is `yStepWith`

* `ySol`: the coefficients of the Gauss–Jordan solution on the block `(i, j)`.
* `ySol_solves`: **`ySol` solves the coefficient systems** of the update of `Y` whenever
  they are consistent.
* `tblStepY_eq`: **the window of `tblStepY` holds the coefficients `yAnswer`** of `ySol`.
* `tblNorm_stepY`: **the doubled window, updated and normalized, is the window of
  `yStepWith`** for `T.double` and `ySol`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix FixedJoin BitStep

variable {K : Type} [Field K] [DecidableEq K] {m n p : ℕ}

local notation "Q" => (m + 2) * n

/-- **The coefficients of the Gauss–Jordan solution** of the update of block `(i, j)`. -/
def ySol (b k : ℕ) (SY : Fin m → Matrix (Fin Q) (Fin Q) K) (ε : ℕ → Bool)
    (T : PTable K (Fin p × Fin Q)) (i j : Fin p) : ℕ → Matrix (Fin n × Fin Q) (Fin Q) K :=
  flatSol (rowIdx n Q k) (Equiv.refl _) (tblSol n 1 b SY ε (tblSub Q (tblWin T k) i j))

omit [DecidableEq K] in
/-- The flattened matrix of the update of block `(i, j)` in the form of `flat_mul`. -/
theorem ySys_flat {b k : ℕ} (SY : Fin m → Matrix (Fin Q) (Fin Q) K)
    (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k) (hn : 0 < n) (i j : Fin p)
    (ε : ℕ → Bool) (u v : Fin (n * Q * k)) :
    tblSys (yDims m n b k) (FPNormRank.yAt SY) ε (tblAt (tblSub Q (tblWin T k) i j)) u v =
      if ((rowIdx n Q k v).2 : ℕ) ≤ ((rowIdx n Q k u).2 : ℕ) then
        ySys SY ⟨0, hn⟩ (optBits ε) (yBlock T i j) ((rowIdx n Q k u).2 - (rowIdx n Q k v).2)
          (rowIdx n Q k u).1 (rowIdx n Q k v).1 else 0 := by
  rw [← ySys_coeff (b := b) SY T hT hn]
  simp only [Prod.mk.eta, rowIdx_fst, rowIdx_snd, Equiv.apply_symm_apply, Fin.coe_divNat]
  rfl

/-- **`ySol` solves the coefficient systems** of the update of `Y` on block `(i, j)` whenever
they are consistent. -/
theorem ySol_solves {b k : ℕ} (SY : Fin m → Matrix (Fin Q) (Fin Q) K) (ε : ℕ → Bool)
    (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k) (hn : 0 < n) (i j : Fin p)
    (h : ∃ x, IsTruncSol k (ySys SY ⟨0, hn⟩ (optBits ε) (yBlock T i j))
      (yRhs b ⟨0, hn⟩ (yBlock T i j)) x) :
    IsTruncSol k (ySys SY ⟨0, hn⟩ (optBits ε) (yBlock T i j)) (yRhs b ⟨0, hn⟩ (yBlock T i j))
      (ySol b k SY ε T i j) := by
  refine flatSol_solves (rowIdx n Q k) (rowIdx n Q k) (Equiv.refl _) _ _ _ _
    (fun u v => ?_) (fun u c => ?_) h
  · exact ySys_flat SY T hT hn i j ε u v
  · change tblRhsCoeff (yDims m n b k) _ (u % k) (u / k) c = _
    rw [← yRhs_coeff (b := b) T hT hn i j]
    simp only [Prod.mk.eta, rowIdx_fst, rowIdx_snd, Equiv.apply_symm_apply, Fin.coe_divNat,
      Equiv.refl_apply]

/-- **An entry of the update of block `(i, j)`** is the convolution with `yRdo` of `ySol`. -/
theorem tblUpdate_y {b k : ℕ} (SY : Fin m → Matrix (Fin Q) (Fin Q) K) (ε : ℕ → Bool)
    (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k) (hn : 0 < n) (i j : Fin p)
    (o : Fin Q) (t : Fin (2 * k)) (c : Fin Q) :
    tblUpdate n 1 b SY ε (tblSub Q (tblWin T k) i j) (o, t) c =
      truncConv (yRdo b ⟨0, hn⟩ (yBlock T i j)) (ySol b k SY ε T i j) t o c := by
  rw [tblUpdate_apply]
  have := flat_mul (μ := Fin Q) (rowIdx n Q k) (Equiv.refl _) (yRdo b ⟨0, hn⟩ (yBlock T i j))
    (fun w : Fin (Q * (2 * k)) => ((finProdFinEquiv.symm w).2 : ℕ))
    (fun w => (finProdFinEquiv.symm w).1)
    (Matrix.of fun (w : Fin (Q * (2 * k))) (v : Fin (n * Q * k)) =>
      tblRead (yDims m n b k) (tblAt (tblSub Q (tblWin T k) i j)) (finProdFinEquiv.symm w).1
        (finProdFinEquiv.symm w).2 v) (fun w v => ?_) (tblSol n 1 b SY ε
      (tblSub Q (tblWin T k) i j)) (finProdFinEquiv (o, t)) c
  · rw [Equiv.symm_apply_apply] at this
    exact this
  · simp only [Matrix.of_apply, tblRead]
    rw [← rowIdx_snd n Q k v]
    split_ifs with h1
    · rw [← yRdo_coeff (b := b) T hT hn i j]
      simp only [Prod.mk.eta, rowIdx_fst, rowIdx_snd, Equiv.apply_symm_apply, Fin.coe_divNat]
    · rfl

/-- **The window of `tblStepY` holds the coefficients `yAnswer`** of `ySol`. -/
theorem tblStepY_eq {b k : ℕ} (SY : Fin m → Matrix (Fin Q) (Fin Q) K) (ε : ℕ → Bool)
    (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k) (hn : 0 < n)
    (x : Fin (p * Q)) (t : Fin (2 * k)) (c : Fin (p * Q)) :
    tblStepY n b p Q SY ε (tblWin T k) (x, t) c =
      yAnswer b ⟨0, hn⟩ T (ySol b k SY ε T) t (finProdFinEquiv.symm x)
        (finProdFinEquiv.symm c) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero fun h => by have := x.isLt; simp [h] at this
  unfold tblStepY
  simp only [Matrix.of_apply]
  unfold tblAt
  rw [dite_eq_left ⟨Nat.mod_lt _ hQ, t.isLt, Nat.mod_lt _ hQ⟩]
  exact tblUpdate_y SY ε T hT hn (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm c).1
    (finProdFinEquiv.symm x).2 t (finProdFinEquiv.symm c).2

/-- **The doubled window, updated and normalized, is the window of `yStepWith`** for
`T.double` and `ySol`, when the bit `ε_0` is the normalization bit `c`. -/
theorem tblNorm_stepY (b : ℕ) (c : Bool) (SY : Fin m → Matrix (Fin Q) (Fin Q) K)
    (ε : ℕ → Bool) (hc : ε 0 = c) (T : PTable K (Fin p × Fin Q))
    (hT : T.coeffs.length = 6 * b) (hn : 0 < n) :
    tblNorm b c (9 * b) (2 * (6 * b)) (2 * T.ord)
        (tblStepY n b p Q SY ε (doubleCoeffWindow (tblWin T (6 * b)))) =
      ((yStepWith b ⟨0, hn⟩ (optBits ε) T.double (ySol b (2 * (6 * b)) SY ε T.double)).ord,
        tblWin (yStepWith b ⟨0, hn⟩ (optBits ε) T.double (ySol b (2 * (6 * b)) SY ε T.double))
          (9 * b)) := by
  have hD : T.double.coeffs.length = 2 * (6 * b) := by simp [PTable.double, hT]
  have hcoef : T.double.ord + ((optBits (m := m) ε none).toNat : ℤ) - 2 * b =
      2 * T.ord + c.toNat - 2 * b := by
    simp [optBits, hc, PTable.double]
  rw [double_tblWin T _ hT]
  unfold yStepWith
  rw [hD, hcoef]
  exact tblNorm_finish b c (by omega) (by omega) (by omega) _ _ _
    fun x t c' => tblStepY_eq SY ε T.double hD hn x t c'

end Counting.ProbePair
