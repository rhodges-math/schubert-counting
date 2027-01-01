module

public import SchubertCounting.Paper.CountingOrderIncidenceSteps
public import SchubertCounting.Paper.CountingPrimeChartPos

/-!
# Encoded holders of the incidence coordinates

A positive holder number names a preceding update or an initial source
coordinate. Zero means that the coordinate has no holder. The latest update
of a coordinate is found by searching the preceding updates in reverse.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open Complexity LinearProgramming PrimeChart VecVer

/-- The dense lower-position index of the source of an update. -/
noncomputable def sourceIndex (y : List Bool) (i : ℕ) : ℕ :=
  prk (nOf y) (source y (changeKey y i))

/-- The dense lower-position index of the target of an update. -/
noncomputable def targetIndex (y : List Bool) (i : ℕ) : ℕ :=
  prk (nOf y) (target y (changeKey y i))

/-- The source index is polynomial-time computable in unary. -/
theorem sourceIndex_ufam : UFam sourceIndex :=
  UFam.of fun hY hI => prk_unary (nOf_unary hY) (source_ufam.at hY (changeKey_ufam.at hY hI))

/-- The target index is polynomial-time computable in unary. -/
theorem targetIndex_ufam : UFam targetIndex :=
  UFam.of fun hY hI => prk_unary (nOf_unary hY) (target_ufam.at hY (changeKey_ufam.at hY hI))

/-- The number of available preceding updates for a holder lookup. -/
noncomputable def changeEnd (y : List Bool) (t : ℕ) : ℕ := min t (changeCount y)

/-- How far back to search to find the most recent update at a position. -/
noncomputable def latestOffset (y : List Bool) (t e : ℕ) : ℕ :=
  firstIdx (fun j => targetIndex y (changeEnd y t - 1 - j) = e) (changeEnd y t)

/-- The latest update, the initial variable if present, or zero. -/
noncomputable def holder (y : List Bool) (t e : ℕ) : ℕ :=
  if latestOffset y t e < changeEnd y t then changeEnd y t - latestOffset y t e
  else if alw y e then changeCount y + alRk y e + 1 else 0

variable {Y : List Bool → List Bool} {T E : List Bool → ℕ}

/-- The bound on the reverse holder search is polynomial-time computable in unary. -/
theorem changeEnd_unary (hY : Y ∈ FP) (hT : UnaryFn T) :
    UnaryFn fun z => changeEnd (Y z) (T z) :=
  hT.min (changeCount_unary hY)

/-- The reverse search for an update is polynomial-time computable in unary. -/
theorem latestOffset_unary (hY : Y ∈ FP) (hT : UnaryFn T) (hE : UnaryFn E) :
    UnaryFn fun z => latestOffset (Y z) (T z) (E z) := by
  let hEnd := changeEnd_unary hY hT
  let hPrev := ((hEnd.comp pairFst_mem_FP).sub (UnaryFn.const 1)).sub UnaryFn.index
  exact UnaryFn.firstIdx_of_iff
    (p := fun z j => targetIndex (Y z) (changeEnd (Y z) (T z) - 1 - j) = E z)
    hEnd (FPPred.eq (targetIndex_ufam.at (fst_comp hY) hPrev) (hE.comp pairFst_mem_FP))
    fun z j _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Holder numbers are polynomial-time computable in unary. -/
theorem holder_unary (hY : Y ∈ FP) (hT : UnaryFn T) (hE : UnaryFn E) :
    UnaryFn fun z => holder (Y z) (T z) (E z) := by
  let hEnd := changeEnd_unary hY hT
  let hOff := latestOffset_unary hY hT hE
  exact UnaryFn.ite (FPPred.lt hOff hEnd) (hEnd.sub hOff)
    (UnaryFn.ite (alw_fpPred hY hE)
      (((changeCount_unary hY).add (alRk_ufam.at hY hE)).add (UnaryFn.const 1))
      (UnaryFn.const 0))

/-- The constant coefficient in an update or observation row over characteristic two. -/
def constantEntry (y : List Bool) (i j e : ℕ) : Prop :=
  (i < changeCount y ∧ (j = i ∨ j + 1 = holder y i (targetIndex y i))) ∨
    (¬ i < changeCount y ∧ j + 1 = holder y (changeCount y) e)

/-- The coefficient of an original parameter in an update row over characteristic two. -/
def letterEntry (y : List Bool) (i j l : ℕ) : Prop :=
  i < changeCount y ∧ j + 1 = holder y i (sourceIndex y i) ∧ l = parameter y (changeKey y i)

variable {I J L : List Bool → ℕ}

/-- The constant-coefficient bit is computable in polynomial time. -/
theorem constantEntry_fp (hY : Y ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) (hE : UnaryFn E) :
    FPPred fun z => constantEntry (Y z) (I z) (J z) (E z) := by
  let hCount := changeCount_unary hY
  let hUpdate := FPPred.lt hI hCount
  let hJ' := hJ.add (UnaryFn.const 1)
  let hOld := holder_unary hY hI (targetIndex_ufam.at hY hI)
  let hRead := holder_unary hY hCount hE
  exact (hUpdate.and ((FPPred.eq hJ hI).or (FPPred.eq hJ' hOld))).or
    (hUpdate.not.and (FPPred.eq hJ' hRead))

/-- The coefficient bit of an original parameter is computable in polynomial time. -/
theorem letterEntry_fp (hY : Y ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) (hL : UnaryFn L) :
    FPPred fun z => letterEntry (Y z) (I z) (J z) (L z) :=
  (FPPred.lt hI (changeCount_unary hY)).and
    ((FPPred.eq (hJ.add (UnaryFn.const 1))
      (holder_unary hY hI (sourceIndex_ufam.at hY hI))).and
        (FPPred.eq hL (parameter_ufam.at hY (changeKey_ufam.at hY hI))))

end Counting.OrderIncidenceCode
