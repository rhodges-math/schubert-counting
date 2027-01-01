module

public import SchubertCounting.Paper.CountingProbePairCodeAgreeX
public import SchubertCounting.Paper.CountingProbePairCodeAgreeYStep

/-!
# The coded update of the first list is `xStepWith`

* `xSol`: the coefficients of the Gauss–Jordan solution of the update of the first list.
* `xSol_solves`: **`xSol` solves the coefficient system** of the update of `X` whenever
  it is consistent.
* `tblStepX_eq`: **the window of `tblStepX` holds the coefficients `xAnswer`** of `xSol`.
* `tblNorm_stepX`: **the updated and normalized window is the window of `xStepWith`**.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix FixedJoin BitStep

variable {K : Type} [Field K] [DecidableEq K] {m n q : ℕ}

local notation "PB" => (m + 2) * n

/-- The order `(((j, u), x), t)` of the rows of the flattened system of the first list. -/
def xRowIdx (n p q k : ℕ) : Fin (n * (p * q) * k) ≃ ((Fin n × Fin q) × Fin p) × Fin k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (xIdx n p q) (Equiv.refl _))

/-- **The coefficients of the Gauss–Jordan solution** of the update of the first list. -/
def xSol (b k : ℕ) (SX : Fin m → Matrix (Fin PB) (Fin PB) K) (ε : ℕ → Bool)
    (T : PTable K (Fin PB × Fin q)) :
    ℕ → Matrix ((Fin n × Fin q) × Fin PB) (Fin q × Fin PB) K :=
  flatSol (xRowIdx n PB q k) (xCol PB q) (tblSol n q b SX ε (tblWin T k))

omit [DecidableEq K] in
/-- The flattened matrix of the first list in the form of `flat_mul`. -/
theorem xSys_flat {b k : ℕ} (SX : Fin m → Matrix (Fin PB) (Fin PB) K)
    (T : PTable K (Fin PB × Fin q)) (hT : T.coeffs.length = k) (hn : 0 < n) (ε : ℕ → Bool)
    (u v : Fin (n * (PB * q) * k)) :
    tblSys (xDims m n q b k) (FPNormRank.yAt SX) ε (tblAt (tblWin T k)) u v =
      if ((xRowIdx n PB q k v).2 : ℕ) ≤ ((xRowIdx n PB q k u).2 : ℕ) then
        xSys SX ⟨0, hn⟩ (optBits ε) T ((xRowIdx n PB q k u).2 - (xRowIdx n PB q k v).2)
          (xRowIdx n PB q k u).1 (xRowIdx n PB q k v).1 else 0 := by
  rw [← xSys_coeff (b := b) SX T hT hn]
  simp only [Prod.mk.eta, xRowIdx, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
    Equiv.refl_apply]
  rfl

/-- **`xSol` solves the coefficient system** of the update of `X` whenever it is
consistent. -/
theorem xSol_solves {b k : ℕ} (SX : Fin m → Matrix (Fin PB) (Fin PB) K) (ε : ℕ → Bool)
    (T : PTable K (Fin PB × Fin q)) (hT : T.coeffs.length = k) (hn : 0 < n)
    (h : ∃ x, IsTruncSol k (xSys SX ⟨0, hn⟩ (optBits ε) T) (xRhs b ⟨0, hn⟩ T) x) :
    IsTruncSol k (xSys SX ⟨0, hn⟩ (optBits ε) T) (xRhs b ⟨0, hn⟩ T) (xSol b k SX ε T) := by
  refine flatSol_solves (xRowIdx n PB q k) (xRowIdx n PB q k) (xCol PB q) _ _ _ _
    (fun u v => ?_) (fun u c => ?_) h
  · exact xSys_flat SX T hT hn ε u v
  · change tblRhsCoeff (xDims m n q b k) _ (u % k) (u / k) c = _
    rw [← xRhs_coeff (b := b) T hT hn]
    simp only [Prod.mk.eta, xRowIdx, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.symm_apply_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
      Equiv.refl_apply]

/-- **An entry of the update of the first list** is the convolution with `xRdo` of `xSol`. -/
theorem tblUpdate_x {b k : ℕ} (SX : Fin m → Matrix (Fin PB) (Fin PB) K) (ε : ℕ → Bool)
    (T : PTable K (Fin PB × Fin q)) (hT : T.coeffs.length = k) (hn : 0 < n)
    (o : Fin (PB * q)) (t : Fin (2 * k)) (c : Fin (PB * q)) :
    tblUpdate n q b SX ε (tblWin T k) (o, t) c =
      truncConv (xRdo b ⟨0, hn⟩ T) (xSol b k SX ε T) t (xCol PB q o) (xCol PB q c) := by
  rw [tblUpdate_apply]
  have := flat_mul (xRowIdx n PB q k) (xCol PB q) (xRdo b ⟨0, hn⟩ T)
    (fun w : Fin (PB * q * (2 * k)) => ((finProdFinEquiv.symm w).2 : ℕ))
    (fun w => xCol PB q (finProdFinEquiv.symm w).1)
    (Matrix.of fun (w : Fin (PB * q * (2 * k))) (v : Fin (n * (PB * q) * k)) =>
      tblRead (xDims m n q b k) (tblAt (tblWin T k)) (finProdFinEquiv.symm w).1
        (finProdFinEquiv.symm w).2 v) (fun w v => ?_) (tblSol n q b SX ε (tblWin T k))
    (finProdFinEquiv (o, t)) c
  · rw [Equiv.symm_apply_apply] at this
    exact this
  · simp only [Matrix.of_apply, tblRead]
    rw [show ((v : ℕ) % k) = ((xRowIdx n PB q k v).2 : ℕ) from rfl]
    split_ifs with h1
    · rw [← xRdo_coeff (b := b) T hT hn]
      simp only [Prod.mk.eta, xRowIdx, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.symm_apply_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
        Equiv.refl_apply]
    · rfl

/-- **The window of `tblStepX` holds the coefficients `xAnswer`** of `xSol`. -/
theorem tblStepX_eq {b k : ℕ} (SX : Fin m → Matrix (Fin PB) (Fin PB) K) (ε : ℕ → Bool)
    (T : PTable K (Fin PB × Fin q)) (hT : T.coeffs.length = k) (hn : 0 < n)
    (o : Fin (PB * q)) (t : Fin (2 * k)) (c : Fin (PB * q)) :
    tblStepX n b q SX ε (tblWin T k) (o, t) c =
      xAnswer b ⟨0, hn⟩ T (xSol b k SX ε T) t (finProdFinEquiv.symm o)
        (finProdFinEquiv.symm c) :=
  tblUpdate_x SX ε T hT hn o t c

/-- **The updated and normalized window is the window of `xStepWith`** for `xSol`, when the
bit `ε_0` is the normalization bit `c`. -/
theorem tblNorm_stepX (b : ℕ) (c : Bool) (SX : Fin m → Matrix (Fin PB) (Fin PB) K)
    (ε : ℕ → Bool) (hc : ε 0 = c) (T : PTable K (Fin PB × Fin q))
    (hT : T.coeffs.length = 9 * b) (hn : 0 < n) :
    tblNorm b c (6 * b) (9 * b) T.ord (tblStepX n b q SX ε (tblWin T (9 * b))) =
      ((xStepWith b ⟨0, hn⟩ (optBits ε) T (xSol b (9 * b) SX ε T)).ord,
        tblWin (xStepWith b ⟨0, hn⟩ (optBits ε) T (xSol b (9 * b) SX ε T)) (6 * b)) := by
  have hcoef : T.ord + ((optBits (m := m) ε none).toNat : ℤ) - 2 * b =
      T.ord + c.toNat - 2 * b := by
    simp [optBits, hc]
  unfold xStepWith
  rw [hT, hcoef]
  exact tblNorm_finish b c (by omega) (by omega) (by omega) _ _ _
    fun x t c' => tblStepX_eq SX ε T hT hn x t c'

end Counting.ProbePair
