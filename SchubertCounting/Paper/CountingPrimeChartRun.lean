module

public import SchubertCounting.Paper.CountingPrimeChartRead

/-!
# The backwards scans and the products of the selected letters, computed

The backwards scan of the insertion word of `w₀u` (`k = 0`) or `w₀v` (`k = 1`) from `w₀w`
(§2.4), and the products of the selected letters, are loops on tables of `n` numbers
(`Counting.PrimeChart.scanSt`, `Counting.PrimeChart.fwdSt`); the choices of the scan are
read off the scan states (`Counting.PrimeChart.cCh`). All are polynomial-time numbers, and on
the input of a triple they are the scan states (`Counting.PrimeChart.scanSt_primeIn`), the
choices (`Counting.PrimeChart.cCh_primeIn`) and the products (`Counting.PrimeChart.fwdSt_primeIn`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra Finset

/-- A guarded exchange: `f` after exchanging `i, i + 1` if `i + 1 < N` and `c`. -/
def gswap (N i : ℕ) (c : Prop) [Decidable c] (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if i + 1 < N ∧ c then swapF i f x else f x

/-- A guarded exchange keeps values below `N` when `f` does. -/
theorem gswap_lt {N i : ℕ} {c : Prop} [Decidable c] {f : ℕ → ℕ} (hf : ∀ x < N, f x < N) {x : ℕ}
    (hx : x < N) : gswap N i c f x < N := by
  unfold gswap swapF
  split_ifs <;> first | exact hf _ hx | exact hf _ (by omega)

/-- Guarded exchanges agree below `N` when their functions and conditions do. -/
theorem gswap_congr {N i : ℕ} {c c' : Prop} [Decidable c] [Decidable c'] {f f' : ℕ → ℕ}
    (hf : ∀ x < N, f x = f' x) (hc : i + 1 < N → (c ↔ c')) {x : ℕ} (hx : x < N) :
    gswap N i c f x = gswap N i c' f' x := by
  unfold gswap swapF
  by_cases hi : i + 1 < N
  · simp only [hi, true_and, hc hi]
    split_ifs <;> exact hf _ (by omega)
  · simp only [hi, false_and, ↓reduceIte]
    exact hf x hx

/-! ### The scan -/

/-- Round `r` of the scan of permutation `k`: the letter `r` from the end. -/
noncomputable def scanG (y : List Bool) (k r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  gswap (nOf y) (cWord y k (cLen y k - 1 - r))
    (f (cWord y k (cLen y k - 1 - r) + 1) < f (cWord y k (cLen y k - 1 - r))) f

/-- **The scan state** after the last `K` letters, at `x`. -/
noncomputable def scanSt (y : List Bool) (k K x : ℕ) : ℕ :=
  cv (nOf y) (tabLoop (nOf y) (nOf y) (scanG y k) K (pval y 2)) x

/-- **The choice of the scan** at the letter `t`. -/
noncomputable def cCh (y : List Bool) (k t : ℕ) : Bool :=
  decide (scanSt y k (cLen y k - 1 - t) (cWord y k t + 1) < scanSt y k (cLen y k - 1 - t)
    (cWord y k t))

/-- Round `r` of the product of the selected letters. -/
noncomputable def fwdG (y : List Bool) (k r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  gswap (nOf y) (cWord y k r) (cCh y k r = true) f

/-- **The product of the selected letters** before the letter `t`, at `x`. -/
noncomputable def fwdSt (y : List Bool) (k t x : ℕ) : ℕ :=
  cv (nOf y) (tabLoop (nOf y) (nOf y) (fwdG y k) t fun x => x) x

/-! ### Polynomial time -/

variable {X : List Bool → List Bool} {I J K : List Bool → ℕ}

/-- Exchanging two values of a polynomial-time family is polynomial-time. -/
theorem swapF_unary {f : List Bool → ℕ → ℕ} (hf : UFam f) (hI : UnaryFn I) (hJ : UnaryFn J) :
    UnaryFn fun z => swapF (I z) (f z) (J z) := by
  unfold swapF
  refine hf.at id_mem_FP (UnaryFn.ite (FPPred.eq hJ hI) (hI.add (UnaryFn.const 1))
    (UnaryFn.ite (FPPred.eq hJ (hI.add (UnaryFn.const 1))) hI hJ))

/-- A guarded exchange of a polynomial-time family is polynomial-time. -/
theorem gswap_unary {N : List Bool → ℕ} {c : List Bool → Prop} [DecidablePred c]
    {f : List Bool → ℕ → ℕ} (hN : UnaryFn N) (hc : FPPred c) (hf : UFam f) (hI : UnaryFn I)
    (hJ : UnaryFn J) : UnaryFn fun z => gswap (N z) (I z) (c z) (f z) (J z) := by
  unfold gswap
  exact UnaryFn.ite ((FPPred.lt (hI.add (UnaryFn.const 1)) hN).and hc) (swapF_unary hf hI hJ)
    (hf.at id_mem_FP hJ)

/-- The entries of a polynomial-time table form a polynomial-time family. -/
theorem cv_ufam {B : List Bool → ℕ} {S : List Bool → List Bool} (hB : UnaryFn B) (hS : S ∈ FP) :
    UFam fun z x => cv (B z) (S z) x :=
  UFam.of fun hX hI => cv_unary (hB.comp hX) (mem_FP_comp hX hS) hI

/-- The scan states are polynomial-time numbers. -/
theorem scanSt_unary {k : ℕ} (hX : X ∈ FP) (hK : UnaryFn K) (hI : UnaryFn I) :
    UnaryFn fun z => scanSt (X z) k (K z) (I z) := by
  have hN : UnaryFn fun z => nOf (X z) := nOf_unary hX
  refine cv_unary hN (tabLoop_mem_FP hN hN hK ?_ ?_) hI
  · exact pval_unary (X := fun y => X (pairFst y)) (fst_comp hX) (UnaryFn.const 2) UnaryFn.index
  · intro Z Y R T hZ hY hR hT
    have hXZ := mem_FP_comp hZ hX
    have hl : UnaryFn fun y => cWord (X (Z y)) k (cLen (X (Z y)) k - 1 - R y) :=
      cWord_ufam.at hXZ (((cLen_unary hXZ).sub (UnaryFn.const 1)).sub hR)
    have hf : UFam fun y x => cv (nOf (X (Z y))) (Y y) x :=
      cv_ufam (nOf_unary hXZ) hY
    exact gswap_unary (nOf_unary hXZ) (FPPred.lt (hf.at id_mem_FP (hl.add (UnaryFn.const 1)))
      (hf.at id_mem_FP hl)) hf hl hT

/-- The choices of the scan form a polynomial-time predicate. -/
theorem cCh_fpPred {k : ℕ} (hX : X ∈ FP) (hI : UnaryFn I) :
    FPPred fun z => cCh (X z) k (I z) = true := by
  unfold cCh
  have hK : UnaryFn fun z => cLen (X z) k - 1 - I z :=
    ((cLen_unary hX).sub (UnaryFn.const 1)).sub hI
  have hw := cWord_ufam (k := k) |>.at hX hI
  exact (FPPred.lt (scanSt_unary hX hK (hw.add (UnaryFn.const 1))) (scanSt_unary hX hK hw)).of_iff
    fun z => decide_eq_true_iff.symm

/-- The products of the selected letters are polynomial-time numbers. -/
theorem fwdSt_unary {k : ℕ} (hX : X ∈ FP) (hK : UnaryFn K) (hI : UnaryFn I) :
    UnaryFn fun z => fwdSt (X z) k (K z) (I z) := by
  have hN : UnaryFn fun z => nOf (X z) := nOf_unary hX
  refine cv_unary hN (tabLoop_mem_FP hN hN hK ?_ ?_) hI
  · exact UnaryFn.index
  · intro Z Y R T hZ hY hR hT
    have hXZ := mem_FP_comp hZ hX
    exact gswap_unary (nOf_unary hXZ) (cCh_fpPred hXZ hR) (cv_ufam (nOf_unary hXZ) hY)
      (cWord_ufam.at hXZ hR) hT

end Counting.PrimeChart
