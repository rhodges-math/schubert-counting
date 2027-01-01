module

public import SchubertCounting.Paper.CountingLinearizeCodeSteps

/-!
# Writing the pencil of `Lin(Σ)` in polynomial time

From the code `y` of a triple and a label we write the coefficient matrices of the pencil `A`
of `Lin(Σ)` over a coded field, the constant matrix first, then the letters `x_i`, then the
letters `y_j`, each row by row. The rows are the equations and the columns the unknowns, both
numbered as in `Linearize.eqnFin` and `Linearize.unkFin`: `N` lower positions, then the updates.
The input is read through `AnchorPencil.primeOf`, as for the update pencil.

* `linPlus`, `linMinus`: the entries `1` and `-1` of the coefficient matrix `l`, in row `i` and
  column `j`.
* `linPencilCode`: **the code of the pencil**.
* `linPencilCode_FP`: it is written in polynomial time.
-/

@[expose] public section

namespace Counting.LinearizeCode

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer

/-- An entry `1` of the coefficient matrix `l` in row `i` and column `j`: in the anchor equation
of a lower position the unknown of its anchor (in `A₀`), in a prescribed zero its final symbol
(in `A₀`), and in the equation of an update its unknown (in `A₀`) and the symbol read by a
letter `xᵢ` (in `Aᵢ`). -/
def linPlus (y : List Bool) (l i j : ℕ) : Prop :=
  (i < numLower (nOf y) ∧ l = 0 ∧
      ((alw y i ∧ j = ancPos y (alRk y i)) ∨ (¬ alw y i ∧ j = linHolder y (linCount y) i))) ∨
    (numLower (nOf y) ≤ i ∧ l = 0 ∧ j = i ∧
      j ≠ linHolder y (i - numLower (nOf y)) (linTgtIdx y (i - numLower (nOf y)))) ∨
    (numLower (nOf y) ≤ i ∧ l ≠ 0 ∧ l - 1 < nPar y 0 ∧
      linLet y (linKey y (i - numLower (nOf y))) = l - 1 ∧
      j = linHolder y (i - numLower (nOf y)) (linSrcIdx y (i - numLower (nOf y))))

/-- An entry `-1` of the coefficient matrix `l` in row `i` and column `j`: in the equation of an
update the symbol it replaces (in `A₀`) and the symbol read by a letter `yⱼ` (in `A_{m_F+j}`). -/
def linMinus (y : List Bool) (l i j : ℕ) : Prop :=
  numLower (nOf y) ≤ i ∧
    ((l = 0 ∧ j = linHolder y (i - numLower (nOf y)) (linTgtIdx y (i - numLower (nOf y))) ∧
        j ≠ i) ∨
      (l ≠ 0 ∧ ¬ l - 1 < nPar y 0 ∧ linLet y (linKey y (i - numLower (nOf y))) = l - 1 ∧
        j = linHolder y (i - numLower (nOf y)) (linSrcIdx y (i - numLower (nOf y)))))

open Classical in
/-- The code of an entry of the pencil: `1`, `-1` or `0`. -/
noncomputable def linEntryCode (F : FieldCode) (c y : List Bool) (l i j : ℕ) : List Bool :=
  if linPlus y l i j then F.one c
  else if linMinus y l i j then F.sub c (F.zero c) (F.one c) else F.zero c

/-- The size `t = N + (number of updates)` of the pencil. -/
noncomputable def linSizeOf (y : List Bool) : ℕ := numLower (nOf y) + linCount y

/-- **The code of the pencil of `Lin(Σ)`**: its `m + 1` coefficient matrices, constant first,
each row by row. -/
noncomputable def linPencilCode (F : FieldCode) (c y : List Bool) : List Bool :=
  (List.range ((nPar y 0 + nPar y 1 + 1) * (linSizeOf y * linSizeOf y))).flatMap fun t =>
    linEntryCode F c y (t / (linSizeOf y * linSizeOf y))
      (t % (linSizeOf y * linSizeOf y) / linSizeOf y)
      (t % (linSizeOf y * linSizeOf y) % linSizeOf y)

/-! ### Polynomial time -/

variable {F : FieldCode} {C Y : List Bool → List Bool} {L I J : List Bool → ℕ}

/-- The entries `1` are found in polynomial time. -/
theorem linPlus_fp (hY : Y ∈ FP) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    FPPred fun z => linPlus (Y z) (L z) (I z) (J z) := by
  let hN := numLower_unary (nOf_unary hY)
  let hk := hI.sub hN
  let hT := linHolder_unary hY hk (linTgtIdx_ufam.at hY hk)
  let hS := linHolder_unary hY hk (linSrcIdx_ufam.at hY hk)
  let hLet := linLet_ufam.at hY (linKey_ufam.at hY hk)
  let hl1 := hL.sub (UnaryFn.const 1)
  let hl0 := FPPred.eq hL (UnaryFn.const 0)
  let hal := alw_fpPred hY hI
  exact ((FPPred.lt hI hN).and (hl0.and ((hal.and (FPPred.eq hJ
      (ancPos_ufam.at hY (alRk_ufam.at hY hI)))).or (hal.not.and (FPPred.eq hJ
        (linHolder_unary hY (linCount_unary hY) hI)))))).or
    (((FPPred.le hN hI).and (hl0.and ((FPPred.eq hJ hI).and (FPPred.eq hJ hT).not))).or
      ((FPPred.le hN hI).and (hl0.not.and ((FPPred.lt hl1 (nPar_unary (k := 0) hY)).and
        ((FPPred.eq hLet hl1).and (FPPred.eq hJ hS))))))

/-- The entries `-1` are found in polynomial time. -/
theorem linMinus_fp (hY : Y ∈ FP) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    FPPred fun z => linMinus (Y z) (L z) (I z) (J z) := by
  let hN := numLower_unary (nOf_unary hY)
  let hk := hI.sub hN
  let hT := linHolder_unary hY hk (linTgtIdx_ufam.at hY hk)
  let hS := linHolder_unary hY hk (linSrcIdx_ufam.at hY hk)
  let hLet := linLet_ufam.at hY (linKey_ufam.at hY hk)
  let hl1 := hL.sub (UnaryFn.const 1)
  let hl0 := FPPred.eq hL (UnaryFn.const 0)
  exact (FPPred.le hN hI).and ((hl0.and ((FPPred.eq hJ hT).and (FPPred.eq hJ hI).not)).or
    (hl0.not.and ((FPPred.lt hl1 (nPar_unary (k := 0) hY)).not.and
      ((FPPred.eq hLet hl1).and (FPPred.eq hJ hS)))))

/-- The entries are encoded in polynomial time. -/
theorem linEntryCode_FP (hC : C ∈ FP) (hY : Y ∈ FP) (hL : UnaryFn L) (hI : UnaryFn I)
    (hJ : UnaryFn J) :
    (fun z => linEntryCode F (C z) (Y z) (L z) (I z) (J z)) ∈ FP := by
  classical
  exact FPPred.ite_mem_FP (linPlus_fp hY hL hI hJ) (mem_FP_comp hC F.one_FP)
    (FPPred.ite_mem_FP (linMinus_fp hY hL hI hJ)
      (F.sub_FP hC (mem_FP_comp hC F.zero_FP) (mem_FP_comp hC F.one_FP))
      (mem_FP_comp hC F.zero_FP))

/-- The size of the pencil is polynomial-time computable in unary. -/
theorem linSizeOf_unary (hY : Y ∈ FP) : UnaryFn fun z => linSizeOf (Y z) :=
  (numLower_unary (nOf_unary hY)).add (linCount_unary hY)

/-- **The pencil of `Lin(Σ)` is written in polynomial time.** -/
theorem linPencilCode_FP (hC : C ∈ FP) (hY : Y ∈ FP) :
    (fun x => linPencilCode F (C x) (Y x)) ∈ FP := by
  have hY' := fst_comp hY
  have hs := linSizeOf_unary hY'
  have hss := hs.mul hs
  exact flatMap_range_mem_FP'
    ((((nPar_unary (k := 0) hY).add (nPar_unary (k := 1) hY)).add (UnaryFn.const 1)).mul
      ((linSizeOf_unary hY).mul (linSizeOf_unary hY)))
    (linEntryCode_FP (fst_comp hC) hY' (UnaryFn.index.div hss) ((UnaryFn.index.mod hss).div hs)
      ((UnaryFn.index.mod hss).mod hs))

end Counting.LinearizeCode
