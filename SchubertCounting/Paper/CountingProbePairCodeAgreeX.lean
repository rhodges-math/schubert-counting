module

public import SchubertCounting.Paper.CountingProbePairCodeAgreeY

/-!
# The update of the first list on windows: coefficients

For a table `T : PTable K (Fin p × Fin q)` with `k` coefficients, `p = (m + 2) n`, the flattened
system solved by `tblUpdate` (base size `n`, passive size `q`) on `tblWin T k` is the coefficient
system `xSys`, `xRhs` of the update (basis index `e = 0`), and its readout is given by `xRdo`.
The rows `(j q + u) p + x` of the congruence are the indices `((j, u), x)` (`xIdx`), and a
column `a q + u` of the window is the index `(u, a)` of `xRhs` (`xCol`).

* `xSys_coeff`, `xRhs_coeff`, `xRdo_coeff`: the coefficients of the flattened system, of its
  right-hand side and of its readout.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix FixedJoin BitStep

variable {K : Type} [Field K] {m n q : ℕ}

local notation "PB" => (m + 2) * n

/-- The rows `(j q + u) p + x` of the congruence of the first list as `((j, u), x)`. -/
def xIdx (n p q : ℕ) : Fin (n * (p * q)) ≃ (Fin n × Fin q) × Fin p :=
  (finCongr (by ring)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))

/-- The value of a row of the congruence of the first list. -/
theorem xIdx_symm_val (n p q : ℕ) (j : Fin n) (u : Fin q) (x : Fin p) :
    (((xIdx n p q).symm ((j, u), x) : Fin (n * (p * q))) : ℕ) = x + p * (u + q * j) := by
  simp [xIdx]

/-- The columns `a q + u` of a window as the index `(u, a)` of `xRhs`. -/
def xCol (p q : ℕ) : Fin (p * q) ≃ Fin q × Fin p :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

/-- A window entry of a table at `u + q x`, `v + q y`. -/
theorem tblAt_win_mk {p k : ℕ} (T : PTable K (Fin p × Fin q)) (hT : T.coeffs.length = k)
    (x : Fin p) (u : Fin q) (y : Fin p) (v : Fin q) (a c t : ℕ) (ha : a = u + q * x)
    (hc : c = v + q * y) : tblAt (tblWin T k) a t c = T.coeff t (x, u) (y, v) := by
  subst ha hc
  have := tblAt_tblWin T k hT (finProdFinEquiv (x, u)) (finProdFinEquiv (y, v)) t
  simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val] at this
  exact this

/-- The dimensions of the update of the first list. -/
abbrev xDims (m n q b k : ℕ) : UpdDims :=
  tblDims n q b m ((m + 2) * n) ((m + 2) * n * q) k

/-- **The coefficients of the matrix of (8.27)** for the first list are those of `xSys`. -/
theorem xSys_coeff {b k : ℕ} (SX : Fin m → Matrix (Fin PB) (Fin PB) K)
    (T : PTable K (Fin PB × Fin q)) (hT : T.coeffs.length = k) (hn : 0 < n) (ε : ℕ → Bool)
    (s : ℕ) (j j' : Fin n) (u v : Fin q) (x x' : Fin PB) :
    tblSysCoeff (xDims m n q b k) (FPNormRank.yAt SX) ε (tblAt (tblWin T k)) s
        ((xIdx n PB q).symm ((j, u), x)) ((xIdx n PB q).symm ((j', v), x')) =
      xSys SX ⟨0, hn⟩ (optBits ε) T s ((j, u), x) ((j', v), x') := by
  have hP : 0 < PB := by nlinarith
  unfold tblSysCoeff xSys rectTensor
  simp only [UpdDims.probeIdx, UpdDims.prodIdx, xIdx_symm_val, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt, Nat.add_mul_div_left _ _ hP,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt x'.isLt, Nat.zero_add, Matrix.of_apply,
    Fintype.sum_option, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range]
  have hj : (j : ℕ) < PB := by nlinarith [j.isLt]
  have hj' : (j' : ℕ) < PB := by nlinarith [j'.isLt]
  congr 1
  · simp only [bitShift_apply, optBits, Option.elim, optLetter, tblLetter, ite_true, xProd,
      probeReadK, contractedCoeffs, Matrix.one_apply, Fin.val_inj]
    have hc : (m + 1) * n + (j' : ℕ) < PB := by nlinarith [j'.isLt]
    by_cases h1 : (ε 0).toNat ≤ s
    · simp only [h1, ↓reduceIte, Matrix.of_apply]
      rw [mul_comm]
      congr 1
      simp only [tblProd, ↓reduceIte, Matrix.add_apply, probeBlk, xBlock, Matrix.of_apply]
      rw [tblAt_win_mk T hT ⟨j, hj⟩ u ⟨_, hc⟩ v _ _ _ rfl (by ring),
        fpf_eq 0 j _ (by simp) hj, fpf_eq (Fin.last (m + 1)) j' _ (by simp; ring) hc]
      congr 1
      by_cases ha0 : j = ⟨0, hn⟩
      · subst ha0
        rw [single_mul_apply_same, one_mul, ite_eq_left_of_eq_true _ _ (by simp),
          tblAt_win_mk T hT ⟨0, hP⟩ u ⟨j', hj'⟩ v _ _ _ (by simp) rfl, Matrix.of_apply,
          fpf_eq 0 ⟨0, hn⟩ _ (by simp) hP, fpf_eq 0 j' _ (by simp) hj']
      · rw [single_mul_apply_of_ne _ _ _ _ _ ha0, ite_eq_right_of_eq_false _ _ (by
          simp only [eq_iff_iff, iff_false, not_lt]
          have : (j : ℕ) ≠ 0 := fun h => ha0 (Fin.ext h)
          nlinarith [Nat.pos_of_ne_zero this])]
    · simp [h1]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [bitShift_apply, optBits, Option.elim, optLetter, tblLetter, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, xProd, probeReadK, contractedCoeffs, FPNormRank.yAt, l.isLt,
      x.isLt, x'.isLt, and_self, dite_true]
    have hc : ((l : ℕ) + 1) * n + (j' : ℕ) < PB := by nlinarith [j'.isLt, l.isLt]
    by_cases h1 : (ε ((l : ℕ) + 1)).toNat ≤ s
    · simp only [h1, ↓reduceIte, tblProd, Nat.add_one_ne_zero, Matrix.neg_apply, probeBlk,
        xBlock, Matrix.of_apply]
      rw [tblAt_win_mk T hT ⟨j, hj⟩ u ⟨_, hc⟩ v _ _ _ rfl (by ring), mul_comm,
        fpf_eq 0 j _ (by simp) hj, fpf_eq (probeCol l) j' _ (by simp [val_probeCol]; ring) hc]
    · simp [h1]

/-- **The coefficients of the right-hand side of (8.27)** for the first list are those of
`xRhs`. -/
theorem xRhs_coeff {b k : ℕ} (T : PTable K (Fin PB × Fin q)) (hT : T.coeffs.length = k)
    (hn : 0 < n) (s : ℕ) (j : Fin n) (u : Fin q) (x : Fin PB) (c : Fin (PB * q)) :
    tblRhsCoeff (xDims m n q b k) (tblAt (tblWin T k)) s ((xIdx n PB q).symm ((j, u), x)) c =
      xRhs b ⟨0, hn⟩ T s ((j, u), x) (xCol PB q c) := by
  have hP : 0 < PB := by nlinarith
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by have := u.isLt; omega
  have hj : (j : ℕ) < PB := by nlinarith [j.isLt]
  unfold tblRhsCoeff xRhs
  simp only [UpdDims.probeIdx, UpdDims.prodIdx, xIdx_symm_val, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt x.isLt, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt x.isLt,
    Nat.zero_add, ite_mat_apply, Matrix.of_apply, xCol, Equiv.trans_apply,
    Equiv.prodComm_apply, finProdFinEquiv_symm_apply, Prod.swap_prod_mk, probeBlk, xBlock]
  by_cases h1 : b ≤ s
  · by_cases h2 : x = c.divNat
    · simp only [h1, h2, Fin.coe_divNat, true_and, ↓reduceIte]
      rw [tblAt_win_mk T hT ⟨j, hj⟩ u ⟨0, hP⟩ c.modNat _ _ _ rfl (by simp),
        fpf_eq 0 j _ (by simp) hj, fpf_eq 0 ⟨0, hn⟩ _ (by simp) hP]
    · have h2' : (x : ℕ) ≠ c / q := fun h => h2 (Fin.ext h)
      simp [h1, h2', h2]
  · simp [h1]

/-- **The coefficients of the matrix of (8.28)** for the first list are those of `xRdo`. -/
theorem xRdo_coeff {b k : ℕ} (T : PTable K (Fin PB × Fin q)) (hT : T.coeffs.length = k)
    (hn : 0 < n) (s : ℕ) (o : Fin (PB * q)) (j' : Fin n) (v : Fin q) (x' : Fin PB) :
    tblReadCoeff (xDims m n q b k) (tblAt (tblWin T k)) s o ((xIdx n PB q).symm ((j', v), x')) =
      xRdo b ⟨0, hn⟩ T s (xCol PB q o) ((j', v), x') := by
  have hP : 0 < PB := by nlinarith
  have hj : (j' : ℕ) < PB := by nlinarith [j'.isLt]
  unfold tblReadCoeff xRdo
  simp only [UpdDims.probeIdx, UpdDims.prodIdx, xIdx_symm_val, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt x'.isLt, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt x'.isLt,
    Nat.zero_add, ite_mat_apply, Matrix.of_apply, xCol, Equiv.trans_apply,
    Equiv.prodComm_apply, finProdFinEquiv_symm_apply, Prod.swap_prod_mk, probeBlk, xBlock]
  by_cases h1 : b ≤ s
  · by_cases h2 : o.divNat = x'
    · have h2' : (o : ℕ) / q = x' := by rw [← h2]; rfl
      simp only [h1, h2', and_self, ↓reduceIte, h2]
      rw [tblAt_win_mk T hT ⟨0, hP⟩ o.modNat ⟨j', hj⟩ v _ _ _ (by simp) rfl,
        fpf_eq 0 j' _ (by simp) hj, fpf_eq 0 ⟨0, hn⟩ _ (by simp) hP]
    · have h2' : (o : ℕ) / q ≠ x' := fun h => h2 (Fin.ext h)
      simp [h1, h2', h2]
  · simp [h1]

end Counting.ProbePair
