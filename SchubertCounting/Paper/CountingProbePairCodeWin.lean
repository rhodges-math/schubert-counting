module

public import SchubertCounting.Paper.CountingProbePairCodeRun
public import SchubertCounting.Paper.CountingProbePairRunDouble
public import SchubertCounting.Paper.CountingProbePairRunInit
public import SchubertCounting.Paper.CountingProbePairRunDigits

/-!
# Tables and windows

A table `T : PTable K (Fin p × Fin q)` with `k` coefficients is stored as the window
`tblWin T k`: row `(o, t)` and column `c` hold entry `(o, c)` of coefficient `t`, with
`o = x q + y` for the table index `(x, y)`. This module relates the operations on windows to
those on tables.

* `optBits`: the bits `ε_0, ε_1, …` as a function on `Option (Fin m)` (`none ↦ ε_0`).
* `optBits_tblFlag_zero`, `optBits_tblFlag_succ`: the bits of the run are `runSignBits` and
  `runDigitBits`.
* `double_tblWin`: substituting `π²` for `π` (`PTable.double`).
* `tblNorm_finish`: the normalization is `finishTable`.
* `initWindow_eq`, `initBlock_eq`: the initial window is that of `initTable`, and the blocks are
  `pqBlock`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix FixedJoin

variable {K : Type} [Field K] {p q : ℕ}

/-- **The window of a table** with `k` coefficients. -/
def tblWin (T : PTable K (Fin p × Fin q)) (k : ℕ) : Matrix (Fin (p * q) × Fin k) (Fin (p * q)) K :=
  Matrix.of fun x c => T.coeff x.2 (finProdFinEquiv.symm x.1) (finProdFinEquiv.symm c)

/-- The bits `ε_0, ε_1, …, ε_m` as a function on `Option (Fin m)`. -/
def optBits {m : ℕ} (ε : ℕ → Bool) : Option (Fin m) → Bool :=
  fun o => o.elim (ε 0) fun i => ε (i.val + 1)

/-- **The bits of the sign iteration** are `runSignBits`. -/
theorem optBits_tblFlag_zero (m W : ℕ) (a : ℕ → ℤ) :
    optBits (m := m) (tblFlag m W 0 a) = runSignBits fun i : Fin m => a i := by
  funext o
  rcases o with _ | i
  · rfl
  · simp only [optBits, Option.elim, tblFlag, runSignBits]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- **The bits of digit iteration `t + 1`** are `runDigitBits W t`. -/
theorem optBits_tblFlag_succ (m W t : ℕ) (a : ℕ → ℤ) :
    optBits (m := m) (tblFlag m W (t + 1) a) = runDigitBits W t fun i : Fin m => a i := by
  funext o
  rcases o with _ | i
  · rfl
  · simp only [optBits, Option.elim, tblFlag, runDigitBits]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- A window entry of a table in range. -/
theorem tblAt_tblWin (T : PTable K (Fin p × Fin q)) (k : ℕ) (hT : T.coeffs.length = k)
    (a c : Fin (p * q)) (t : ℕ) :
    tblAt (tblWin T k) a t c = T.coeff t (finProdFinEquiv.symm a) (finProdFinEquiv.symm c) := by
  unfold tblAt
  by_cases ht : t < k
  · rw [dite_eq_left ⟨a.isLt, ht, c.isLt⟩]
    rfl
  · rw [dite_eq_right (by omega)]
    have : T.coeff t = 0 := by
      simp only [PTable.coeff]
      rw [List.getD_eq_default _ _ (by omega)]
    rw [this]
    rfl

/-- A coefficient of a table whose list is given by `List.ofFn`. -/
theorem coeff_ofFn {ι : Type*} {n : ℕ} (d : ℤ) (f : Fin n → Matrix ι ι K) {j : ℕ}
    (hj : j < n) : (⟨d, List.ofFn f⟩ : PTable K ι).coeff j = f ⟨j, hj⟩ := by
  simp [PTable.coeff, List.getD_eq_getElem?_getD, hj]

/-- **Substituting `π²` for `π`** on windows is `PTable.double`. -/
theorem double_tblWin (T : PTable K (Fin p × Fin q)) (k : ℕ) (hT : T.coeffs.length = k) :
    doubleCoeffWindow (tblWin T k) = tblWin T.double (2 * k) := by
  ext ⟨x, j⟩ c
  simp only [doubleCoeffWindow, tblWin, Matrix.of_apply, PTable.double]
  rw [coeff_ofFn _ _ (by omega)]
  split_ifs <;> rfl

variable [DecidableEq K]

/-- **The normalization is `finishTable`**: if the window `W` holds the coefficients `G_t`,
`t < N`, and `k ≤ N`, `M = k - 3b`, `M + k ≤ N`, then `tblNorm` returns the order and the window
of `finishTable G k b (d + ε_0 - 2b)`. -/
theorem tblNorm_finish (b : ℕ) (c : Bool) {M k N : ℕ} (hM : M = k - 3 * b) (hk : k ≤ N)
    (hMk : M + k ≤ N) (d : ℤ) (G : ℕ → Matrix (Fin p × Fin q) (Fin p × Fin q) K)
    (W : Matrix (Fin (p * q) × Fin N) (Fin (p * q)) K)
    (hW : ∀ x (t : Fin N) c, W (x, t) c = G t (finProdFinEquiv.symm x) (finProdFinEquiv.symm c)) :
    tblNorm b c M k d W =
      ((finishTable G k b (d + c.toNat - 2 * b)).ord,
        tblWin (finishTable G k b (d + c.toNat - 2 * b)) M) := by
  have hlead : tblLead (tblHead k W) = firstNz G k := by
    obtain ⟨h1, h2, h3⟩ := firstNz_spec G k
    have hP : ∀ t < k, (¬ ∀ a < p * q, ∀ c < p * q, tblAt (tblHead k W) a t c = 0) ↔
        G t ≠ 0 := by
      intro t ht
      have hent : ∀ a c : Fin (p * q), tblAt (tblHead k W) a t c =
          G t (finProdFinEquiv.symm a) (finProdFinEquiv.symm c) := by
        intro a c
        unfold tblAt tblHead dropCoeffWindow
        rw [dite_eq_left ⟨a.isLt, ht, c.isLt⟩]
        simp only [Matrix.of_apply, Nat.zero_add]
        rw [dite_eq_left (by omega)]
        exact hW a ⟨t, by omega⟩ c
      constructor
      · intro h hG
        refine h fun a ha c hc => ?_
        rw [hent ⟨a, ha⟩ ⟨c, hc⟩, hG]
        rfl
      · intro hG h
        refine hG (Matrix.ext fun x y => ?_)
        have := h _ (finProdFinEquiv x).isLt _ (finProdFinEquiv y).isLt
        rw [show (finProdFinEquiv x : ℕ) = ((finProdFinEquiv x : Fin (p * q)) : ℕ) from rfl,
          hent (finProdFinEquiv x) (finProdFinEquiv y)] at this
        simpa using this
    unfold tblLead
    refine FPLinearAlgebra.firstIdx_eq_of h1 (fun t ht => ?_) fun ht => ?_
    · rw [hP t (by omega)]
      exact not_not.mpr (h2 t ht)
    · exact (hP _ ht).mpr (h3 ht)
  unfold tblNorm finishTable
  rw [hlead]
  refine Prod.ext ?_ ?_
  · simp only
    omega
  · ext ⟨x, j⟩ y
    simp only [dropCoeffWindow, tblWin, Matrix.of_apply]
    have hj : firstNz G k + j.val < N := by
      have := (firstNz_spec G k).1
      have := j.isLt
      omega
    rw [dite_eq_left hj, hW, coeff_ofFn _ _ (by have := j.isLt; omega)]

omit [DecidableEq K] in
/-- **The initial window** of a block is the window of `initTable`. -/
theorem initWindow_eq (B : Matrix (Fin p × Fin q) (Fin p × Fin q) K) (k : ℕ) :
    initWindow B k = tblWin (initTable B k) k := by
  ext ⟨x, j⟩ c
  simp only [initWindow, tblWin, initTable, Matrix.of_apply]
  rw [coeff_ofFn _ _ j.isLt]
  split_ifs <;> rfl

omit [DecidableEq K] in
/-- The blocks `initBlock` are the blocks `pqBlock` of the run. -/
theorem initBlock_eq {t : ℕ} {R : Type*}
    (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) R) (r c : Fin t) :
    initBlock M r c = pqBlock M r c :=
  rfl

end Counting.ProbePair
