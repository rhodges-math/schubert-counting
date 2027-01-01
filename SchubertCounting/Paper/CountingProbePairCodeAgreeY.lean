module

public import SchubertCounting.Paper.CountingProbePairCodeWin
public import SchubertCounting.Paper.CountingProbePairCodeFlat

/-!
# The update of the second list on windows is the update of `Y`

For a table `T : PTable K (Fin p × Fin q)` with `k` coefficients, `q = (m + 2) n`, the flattened
system solved by `tblUpdate` on the block `(i, j)` of `tblWin T k` is the coefficient system of
`ySys`, `yRhs` (basis index `e = 0`), and its readout is the convolution with `yRdo`.

* `tblSol`: the Gauss–Jordan solution of the flattened system of `tblUpdate`.
* `ySys_coeff`, `yRhs_coeff`, `yRdo_coeff`: the coefficients of the flattened system, of its
  right-hand side and of its readout on the block `(i, j)` are those of `ySys`, `yRhs`, `yRdo`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix FixedJoin BitStep

variable {K : Type} [Field K] [DecidableEq K]

/-- **The Gauss–Jordan solution** of the flattened system of `tblUpdate` (free variables zero). -/
def tblSol (nT g b : ℕ) {m l n k : ℕ} (S : Fin m → Matrix (Fin l) (Fin l) K) (ε : ℕ → Bool)
    (W : Matrix (Fin n × Fin k) (Fin n) K) :
    Matrix (Fin (tblDims nT g b m l n k).rows) (Fin n) K :=
  congruenceColumns
    (Matrix.of fun u v : Fin (tblDims nT g b m l n k).rows =>
      tblSys (tblDims nT g b m l n k) (FPNormRank.yAt S) ε (tblAt W) u v)
    (Matrix.of fun (u : Fin (tblDims nT g b m l n k).rows) (c : Fin n) =>
      tblRhs (tblDims nT g b m l n k) (tblAt W) u c)

/-- `tblUpdate` is the readout of `tblSol`. -/
theorem tblUpdate_apply (nT g b : ℕ) {m l n k : ℕ} (S : Fin m → Matrix (Fin l) (Fin l) K)
    (ε : ℕ → Bool) (W : Matrix (Fin n × Fin k) (Fin n) K) (o : Fin n) (t : Fin (2 * k))
    (c : Fin n) :
    tblUpdate nT g b S ε W (o, t) c =
      ((Matrix.of fun (w : Fin (n * (2 * k))) (v : Fin (tblDims nT g b m l n k).rows) =>
        tblRead (tblDims nT g b m l n k) (tblAt W) (finProdFinEquiv.symm w).1
          (finProdFinEquiv.symm w).2 v) * tblSol nT g b S ε W) (finProdFinEquiv (o, t)) c := by
  simp only [tblUpdate, congruenceReadMatrix, congruenceReadFin, tblSol, Equiv.coe_refl,
    Matrix.submatrix_id_id, Matrix.submatrix_apply, Equiv.symm_symm]
  rfl

/-- The order `((j, x), t)` of the rows `(j l + x) k + t` of a flattened system. -/
def rowIdx (n l k : ℕ) : Fin (n * l * k) ≃ (Fin n × Fin l) × Fin k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))

/-- The coefficient index of a row of a flattened system. -/
theorem rowIdx_snd (n l k : ℕ) (u : Fin (n * l * k)) : ((rowIdx n l k u).2 : ℕ) = u % k :=
  rfl

/-- The block index of a row of a flattened system. -/
theorem rowIdx_fst (n l k : ℕ) (u : Fin (n * l * k)) :
    (rowIdx n l k u).1 = finProdFinEquiv.symm u.divNat :=
  rfl

/-- `(i Q + a) / Q = i` for `a < Q`. -/
theorem mul_add_div_of_lt {Q a : ℕ} (i : ℕ) (ha : a < Q) : (i * Q + a) / Q = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- `(i Q + a) % Q = a` for `a < Q`. -/
theorem mul_add_mod_of_lt {Q a : ℕ} (i : ℕ) (ha : a < Q) : (i * Q + a) % Q = a := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- `finProdFinEquiv.symm` at `i Q + a`. -/
theorem fpf_symm_mk {P Q : ℕ} (i : Fin P) (a : Fin Q) (h : i.val * Q + a.val < P * Q) :
    finProdFinEquiv.symm (⟨i.val * Q + a.val, h⟩ : Fin (P * Q)) = (i, a) :=
  Prod.ext (Fin.ext (mul_add_div_of_lt i.val a.isLt)) (Fin.ext (mul_add_mod_of_lt i.val a.isLt))

variable {m n p : ℕ}

local notation "Q" => (m + 2) * n

omit [DecidableEq K] in
/-- Entry `(a, t, c)` of block `(i, j)` of the window of a table. -/
theorem tblAt_tblSub {k : ℕ} (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k)
    (i j : Fin p) (a c : Fin Q) (t : ℕ) :
    tblAt (tblSub Q (tblWin T k) i j) a t c = T.coeff t (i, a) (j, c) := by
  have hi : i.val * Q + a.val < p * Q := by nlinarith [i.isLt, a.isLt]
  have hj : j.val * Q + c.val < p * Q := by nlinarith [j.isLt, c.isLt]
  by_cases ht : t < k
  · unfold tblAt
    rw [dite_eq_left ⟨a.isLt, ht, c.isLt⟩]
    simp only [tblSub, Matrix.of_apply]
    rw [tblAt_tblWin T k hT ⟨_, hi⟩ ⟨_, hj⟩, fpf_symm_mk i a hi, fpf_symm_mk j c hj]
  · unfold tblAt
    rw [dite_eq_right (by omega)]
    have : T.coeff t = 0 := by
      simp only [PTable.coeff]
      rw [List.getD_eq_default _ _ (by omega)]
    rw [this]
    rfl

omit [DecidableEq K] in
/-- An entry of a shifted coefficient. -/
theorem bitShift_apply {ι κ : Type*} (e : Bool) (X : ℕ → Matrix ι κ K) (t : ℕ) (a : ι) (c : κ) :
    bitShift e X t a c = if e.toNat ≤ t then X (t - e.toNat) a c else 0 := by
  unfold bitShift
  split_ifs <;> rfl

/-- `⟨v, h⟩ = finProdFinEquiv (i, a)` for `v = a + Q i`. -/
theorem fpf_eq {A B : ℕ} (i : Fin A) (a : Fin B) (v : ℕ) (hv : v = a + B * i)
    (h : v < A * B) : (⟨v, h⟩ : Fin (A * B)) = finProdFinEquiv (i, a) :=
  Fin.ext (by simp [hv])

/-- The dimensions of the update of block `(i, j)` for the second list. -/
abbrev yDims (m n b k : ℕ) : UpdDims := tblDims n 1 b m ((m + 2) * n) ((m + 2) * n) k

omit [DecidableEq K] in
/-- **The coefficients of the matrix of (8.27)** on block `(i, j)` are those of `ySys`. -/
theorem ySys_coeff {b k : ℕ} (SY : Fin m → Matrix (Fin Q) (Fin Q) K)
    (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k) (hn : 0 < n) (i j : Fin p)
    (ε : ℕ → Bool) (s : ℕ) (a a' : Fin n) (x x' : Fin Q) :
    tblSysCoeff (yDims m n b k) (FPNormRank.yAt SY) ε (tblAt (tblSub ((m + 2) * n)
        (tblWin T k) i j)) s
        (finProdFinEquiv (a, x)) (finProdFinEquiv (a', x')) =
      ySys SY ⟨0, hn⟩ (optBits ε) (yBlock T i j) s (a, x) (a', x') := by
  have hR : ∀ (a : Fin n) (x : Fin ((m + 2) * n)),
      ((finProdFinEquiv (a, x) : Fin (n * ((m + 2) * n))) : ℕ) = a * ((m + 2) * n) + x :=
    fun a x => by simp only [finProdFinEquiv_apply_val]; ring
  unfold tblSysCoeff ySys rectTensor
  simp only [UpdDims.probeIdx, UpdDims.prodIdx, hR, mul_add_div_of_lt _ x.isLt,
    mul_add_mod_of_lt _ x.isLt, mul_add_div_of_lt _ x'.isLt, mul_add_mod_of_lt _ x'.isLt,
    Matrix.of_apply, Fintype.sum_option, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · simp only [bitShift_apply, optBits, Option.elim, optLetter, tblLetter, ite_true, probeReadK,
      contractedCoeffs, Matrix.one_apply, Fin.val_inj]
    have ha : (a : ℕ) < (m + 2) * n := by nlinarith [a.isLt]
    have hc : (m + 1) * (n * 1) + (a' : ℕ) < (m + 2) * n := by nlinarith [a'.isLt]
    by_cases h1 : (ε 0).toNat ≤ s
    · simp only [h1, ↓reduceIte]
      rw [mul_comm]
      congr 1
      simp only [tblProd, ↓reduceIte, Matrix.add_apply, probeBlk, yBlock, Matrix.of_apply]
      rw [tblAt_tblSub T hT i j ⟨a, ha⟩ ⟨_, hc⟩, fpf_eq 0 a _ (by simp) ha,
        fpf_eq (Fin.last (m + 1)) a' _ (by simp; ring) hc]
      congr 1
      by_cases ha0 : a = ⟨0, hn⟩
      · subst ha0
        have hc0 : (a' : ℕ) < (m + 2) * n := by nlinarith [a'.isLt]
        rw [single_mul_apply_same, one_mul, ite_eq_left_of_eq_true _ _ (by simp),
          tblAt_tblSub T hT i j ⟨0, ha⟩ ⟨_, hc0⟩, Matrix.of_apply, fpf_eq 0 ⟨0, hn⟩ _ (by simp) ha,
          fpf_eq 0 a' _ (by simp) hc0]
      · rw [single_mul_apply_of_ne _ _ _ _ _ ha0, ite_eq_right_of_eq_false _ _ (by
          simp only [Nat.lt_one_iff, eq_iff_iff, iff_false]
          exact fun h => ha0 (Fin.ext h))]
    · simp [h1]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [bitShift_apply, optBits, Option.elim, optLetter, tblLetter, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, probeReadK, contractedCoeffs, FPNormRank.yAt, l.isLt, x.isLt,
      x'.isLt, and_self, dite_true]
    have hc : ((l : ℕ) + 1) * (n * 1) + (a' : ℕ) < (m + 2) * n := by nlinarith [a'.isLt, l.isLt]
    by_cases h1 : (ε ((l : ℕ) + 1)).toNat ≤ s
    · simp only [h1, ↓reduceIte, tblProd, Nat.add_one_ne_zero, Matrix.neg_apply, probeBlk, yBlock,
        Matrix.of_apply]
      have ha : (a : ℕ) < (m + 2) * n := by nlinarith [a.isLt]
      rw [tblAt_tblSub T hT i j ⟨a, ha⟩ ⟨_, hc⟩, mul_comm, fpf_eq 0 a _ (by simp) ha,
        fpf_eq (probeCol l) a' _ (by simp [val_probeCol]; ring) hc]
    · simp [h1]

omit [DecidableEq K] in
/-- An entry of a matrix chosen by a condition. -/
theorem ite_mat_apply {ι κ : Type*} (c : Prop) [Decidable c] (M : Matrix ι κ K) (a : ι) (d : κ) :
    (if c then M else 0) a d = if c then M a d else 0 := by
  split_ifs <;> rfl

omit [DecidableEq K] in
/-- **The coefficients of the right-hand side of (8.27)** on block `(i, j)` are those of
`yRhs`. -/
theorem yRhs_coeff {b k : ℕ} (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k)
    (hn : 0 < n) (i j : Fin p) (s : ℕ) (a : Fin n) (x c : Fin Q) :
    tblRhsCoeff (yDims m n b k) (tblAt (tblSub Q (tblWin T k) i j)) s (finProdFinEquiv (a, x)) c =
      yRhs b ⟨0, hn⟩ (yBlock T i j) s (a, x) c := by
  have hR : ((finProdFinEquiv (a, x) : Fin (n * Q)) : ℕ) = a * Q + x := by
    simp only [finProdFinEquiv_apply_val]; ring
  have ha : (a : ℕ) < Q := by nlinarith [a.isLt]
  have h0 : 0 < Q := by nlinarith [a.isLt]
  unfold tblRhsCoeff yRhs
  simp only [UpdDims.probeIdx, UpdDims.prodIdx, hR, mul_add_div_of_lt _ x.isLt,
    mul_add_mod_of_lt _ x.isLt, Nat.div_one, Nat.mod_one, ite_mat_apply, Matrix.of_apply,
    probeBlk, yBlock, Fin.val_inj]
  by_cases h1 : b ≤ s
  · by_cases h2 : x = c
    · simp only [h1, h2, and_self, ↓reduceIte]
      rw [tblAt_tblSub T hT i j ⟨a, ha⟩ ⟨0, h0⟩, fpf_eq 0 a _ (by simp) ha,
        fpf_eq 0 ⟨0, hn⟩ _ (by simp) h0]
    · simp [h1, h2]
  · simp [h1]

omit [DecidableEq K] in
/-- **The coefficients of the matrix of (8.28)** on block `(i, j)` are those of `yRdo`. -/
theorem yRdo_coeff {b k : ℕ} (T : PTable K (Fin p × Fin Q)) (hT : T.coeffs.length = k)
    (hn : 0 < n) (i j : Fin p) (s : ℕ) (o : Fin Q) (a' : Fin n) (x' : Fin Q) :
    tblReadCoeff (yDims m n b k) (tblAt (tblSub Q (tblWin T k) i j)) s o
        (finProdFinEquiv (a', x')) =
      yRdo b ⟨0, hn⟩ (yBlock T i j) s o (a', x') := by
  have hR : ((finProdFinEquiv (a', x') : Fin (n * Q)) : ℕ) = a' * Q + x' := by
    simp only [finProdFinEquiv_apply_val]; ring
  have ha : (a' : ℕ) < Q := by nlinarith [a'.isLt]
  have h0 : 0 < Q := by nlinarith [a'.isLt]
  unfold tblReadCoeff yRdo
  simp only [UpdDims.probeIdx, UpdDims.prodIdx, hR, mul_add_div_of_lt _ x'.isLt,
    mul_add_mod_of_lt _ x'.isLt, Nat.div_one, Nat.mod_one, ite_mat_apply, Matrix.of_apply,
    probeBlk, yBlock, Fin.val_inj]
  by_cases h1 : b ≤ s
  · by_cases h2 : o = x'
    · simp only [h1, h2, and_self, ↓reduceIte]
      rw [tblAt_tblSub T hT i j ⟨0, h0⟩ ⟨a', ha⟩, fpf_eq 0 a' _ (by simp) ha,
        fpf_eq 0 ⟨0, hn⟩ _ (by simp) h0]
    · simp [h1, h2]
  · simp [h1]

end Counting.ProbePair
