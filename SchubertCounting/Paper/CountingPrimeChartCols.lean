module

public import SchubertCounting.Paper.CountingPrimeChartSteps

/-!
# The column system of the square system, computed

For the second chart `(a', z) = (w₀v, w₀w)` the steps of the column system (`chartCols`) are
the shears of `chartSteps` (`Counting.PrimeChart.chartCols_p`, `Counting.PrimeChart.chartCols_c`).
A version is written as a number (`verKey`: `j` for the initial version of column `j`, `n + g`
for the version made at step `g`). On the input of a triple:
* the current version of a column (`hold`) is the last step updating it
  (`Counting.PrimeChart.verKey_hold`, `Counting.PrimeChart.holdK`);
* the support of the current version of a column (`colSupp`) is a table of bits computed by a
  loop over the steps (`Counting.PrimeChart.mem_colSupp`, `Counting.PrimeChart.csSt`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra Finset

/-- The column updated at step `g`. -/
noncomputable def cP (y : List Bool) (g : ℕ) : ℕ := shC y 1 (nPar y 1 - 1 - g)

/-- The column supplying the multiple at step `g`. -/
noncomputable def cC (y : List Bool) (g : ℕ) : ℕ := shR y 1 (nPar y 1 - 1 - g)

/-- The last step before `t` updating column `j`, plus one (zero if none). -/
noncomputable def lastP (y : List Bool) (t j : ℕ) : ℕ :=
  (range (min t (nPar y 1))).sup fun g => if cP y g = j then g + 1 else 0

/-- **The current version of column `j` after `t` steps**, as a number. -/
noncomputable def holdK (y : List Bool) (t j : ℕ) : ℕ :=
  if lastP y t j = 0 then j else nOf y + lastP y t j - 1

/-- Round `g` of the supports: the row of `p g` becomes its union with the row of `c g`. -/
noncomputable def csG (y : List Bool) (g : ℕ) (f : ℕ → ℕ) (e : ℕ) : ℕ :=
  if e / nOf y = cP y g ∧ cC y g < nOf y then max (f e) (f (cC y g * nOf y + e % nOf y)) else f e

/-- The initial supports: entry `j n + i` is `1` iff `j ≤ i` and `z⁻¹(i) ≤ z⁻¹(j)`. -/
noncomputable def cs0 (y : List Bool) (e : ℕ) : ℕ :=
  if e / nOf y ≤ e % nOf y ∧ pinv y 2 (e % nOf y) ≤ pinv y 2 (e / nOf y) then 1 else 0

/-- **The supports after `t` steps**: entry `j n + i` is `1` iff `i` is in the support of the
current version of column `j`. -/
noncomputable def csSt (y : List Bool) (t e : ℕ) : ℕ :=
  cv 1 (tabLoop 1 (nOf y * nOf y) (csG y) t (cs0 y)) e

/-! ### Polynomial time -/

variable {X : List Bool → List Bool} {I J : List Bool → ℕ}

/-- The updated columns form a polynomial-time family. -/
theorem cP_ufam : UFam cP :=
  UFam.of fun hX hI => shC_ufam.at hX (((nPar_unary hX).sub (UnaryFn.const 1)).sub hI)

/-- The columns supplying the multiples form a polynomial-time family. -/
theorem cC_ufam : UFam cC :=
  UFam.of fun hX hI => shR_ufam.at hX (((nPar_unary hX).sub (UnaryFn.const 1)).sub hI)

/-- The supports after `t` steps are polynomial-time numbers. -/
theorem csSt_unary (hX : X ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    UnaryFn fun z => csSt (X z) (I z) (J z) := by
  have hN : UnaryFn fun z => nOf (X z) := nOf_unary hX
  refine cv_unary (UnaryFn.const 1) (tabLoop_mem_FP (UnaryFn.const 1) (hN.mul hN) hI ?_ ?_) hJ
  · have hN' : UnaryFn fun q => nOf (X (pairFst q)) := nOf_unary (fst_comp hX)
    have he : UnaryFn fun q : List Bool => (pairSnd q).length := UnaryFn.index
    exact UnaryFn.ite ((FPPred.le (he.div hN') (he.mod hN')).and (FPPred.le
      (pinv_unary (fst_comp hX) (UnaryFn.const 2) (he.mod hN'))
      (pinv_unary (fst_comp hX) (UnaryFn.const 2) (he.div hN')))) (UnaryFn.const 1)
      (UnaryFn.const 0)
  · intro Z Y R T hZ hY hR hT
    have hXZ := mem_FP_comp hZ hX
    have hN' : UnaryFn fun q => nOf (X (Z q)) := nOf_unary hXZ
    have hf : UFam fun q e => cv 1 (Y q) e := cv_ufam (UnaryFn.const 1) hY
    have hc := cC_ufam.at hXZ hR
    exact UnaryFn.ite ((FPPred.eq (hT.div hN') (cP_ufam.at hXZ hR)).and (FPPred.lt hc hN'))
      (UnaryFn.max (hf.at id_mem_FP hT) (hf.at id_mem_FP ((hc.mul hN').add (hT.mod hN'))))
      (hf.at id_mem_FP hT)

end Counting.PrimeChart
