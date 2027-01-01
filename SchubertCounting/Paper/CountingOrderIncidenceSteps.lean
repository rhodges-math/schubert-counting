module

public import SchubertCounting.Paper.CountingPrimeChartSteps

/-!
# Polynomial-time enumeration of incidence changes

A candidate update specifies a shear and a coordinate. The candidates
run through the second chart in reverse, then the first chart in reverse.
Scanning the lower triangular support gives the update indices.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open Complexity LinearProgramming PrimeChart

/-- The number of coordinate candidates in the inverse column pass. -/
noncomputable def columnCount (y : List Bool) : ℕ := nOf y * nPar y 1

/-- The total number of coordinate candidates in both passes. -/
noncomputable def candidateCount (y : List Bool) : ℕ := columnCount y + nOf y * nPar y 0

/-- The row or column number varied inside a shear. -/
noncomputable def coordinate (y : List Bool) (i : ℕ) : ℕ := i % nOf y

/-- A candidate number in one reverse pass gives its parameter in forward chart order. -/
noncomputable def reverseParameter (y : List Bool) (family i : ℕ) : ℕ :=
  nPar y family - 1 - i / nOf y

/-- The smaller numbered row of the shear at a candidate index. -/
noncomputable def parent (y : List Bool) (i : ℕ) : ℕ :=
  if i < columnCount y then shC y 1 (reverseParameter y 1 i)
  else shC y 0 (reverseParameter y 0 (i - columnCount y))

/-- The larger numbered row of the shear at a candidate index. -/
noncomputable def child (y : List Bool) (i : ℕ) : ℕ :=
  if i < columnCount y then shR y 1 (reverseParameter y 1 i)
  else shR y 0 (reverseParameter y 0 (i - columnCount y))

/-- The parameter number of a candidate, with the row-chart letters first. -/
noncomputable def parameter (y : List Bool) (i : ℕ) : ℕ :=
  if i < columnCount y then nPar y 0 + reverseParameter y 1 i
  else reverseParameter y 0 (i - columnCount y)

/-- The row-major key of the supplying position. -/
noncomputable def source (y : List Bool) (i : ℕ) : ℕ :=
  if i < columnCount y then coordinate y i * nOf y + child y i
  else parent y i * nOf y + coordinate y i

/-- The row-major key of the changed position. -/
noncomputable def target (y : List Bool) (i : ℕ) : ℕ :=
  if i < columnCount y then coordinate y i * nOf y + parent y i
  else child y i * nOf y + coordinate y i

/-- A candidate is kept exactly when its supplying position is lower triangular. -/
def keep (y : List Bool) (i : ℕ) : Prop :=
  i < candidateCount y ∧ parent y i < child y i ∧
    ((i < columnCount y ∧ child y i ≤ coordinate y i) ∨
      (¬ i < columnCount y ∧ coordinate y i ≤ parent y i))

/-- Whether a candidate is kept is decidable. -/
noncomputable instance (y : List Bool) : DecidablePred (keep y) :=
  fun _i => inferInstanceAs (Decidable (_ ∧ _))

/-- One at a retained candidate and zero at the other candidates. -/
noncomputable def keepOne (y : List Bool) (i : ℕ) : ℕ :=
  if keep y i then 1 else 0

/-- The number of retained coordinate updates. -/
noncomputable def changeCount (y : List Bool) : ℕ := bstart (keepOne y) (candidateCount y)

/-- The candidate index of a retained update. -/
noncomputable def changeKey (y : List Bool) (i : ℕ) : ℕ :=
  bidx (keepOne y) (candidateCount y) i

variable {Y : List Bool → List Bool} {I : List Bool → ℕ}

/-- The size of the column candidate range is polynomial-time computable in unary. -/
theorem columnCount_unary (hY : Y ∈ FP) : UnaryFn fun z => columnCount (Y z) :=
  (nOf_unary hY).mul (nPar_unary hY)

/-- The size of the full candidate range is polynomial-time computable in unary. -/
theorem candidateCount_unary (hY : Y ∈ FP) : UnaryFn fun z => candidateCount (Y z) :=
  (columnCount_unary hY).add ((nOf_unary hY).mul (nPar_unary hY))

/-- The varying row or column number is polynomial-time computable in unary. -/
theorem coordinate_ufam : UFam coordinate :=
  UFam.of fun hY hI => hI.mod (nOf_unary hY)

private theorem reverseParameter_unary (hY : Y ∈ FP) (hI : UnaryFn I) (family : ℕ) :
    UnaryFn fun z => reverseParameter (Y z) family (I z) :=
  ((nPar_unary hY).sub (UnaryFn.const 1)).sub (hI.div (nOf_unary hY))

/-- The smaller row number of each shear is polynomial-time computable in unary. -/
theorem parent_ufam : UFam parent :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (columnCount_unary hY))
    ((shC_ufam (k := 1)).at hY (reverseParameter_unary hY hI 1))
    ((shC_ufam (k := 0)).at hY (reverseParameter_unary hY (hI.sub (columnCount_unary hY)) 0))

/-- The larger row number of each shear is polynomial-time computable in unary. -/
theorem child_ufam : UFam child :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (columnCount_unary hY))
    ((shR_ufam (k := 1)).at hY (reverseParameter_unary hY hI 1))
    ((shR_ufam (k := 0)).at hY (reverseParameter_unary hY (hI.sub (columnCount_unary hY)) 0))

/-- The letter index in an update is polynomial-time computable in unary. -/
theorem parameter_ufam : UFam parameter :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (columnCount_unary hY))
    ((nPar_unary hY).add (reverseParameter_unary hY hI 1))
    (reverseParameter_unary hY (hI.sub (columnCount_unary hY)) 0)

/-- The source key is polynomial-time computable in unary. -/
theorem source_ufam : UFam source :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (columnCount_unary hY))
    (((coordinate_ufam.at hY hI).mul (nOf_unary hY)).add (child_ufam.at hY hI))
    (((parent_ufam.at hY hI).mul (nOf_unary hY)).add (coordinate_ufam.at hY hI))

/-- The target key is polynomial-time computable in unary. -/
theorem target_ufam : UFam target :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (columnCount_unary hY))
    (((coordinate_ufam.at hY hI).mul (nOf_unary hY)).add (parent_ufam.at hY hI))
    (((child_ufam.at hY hI).mul (nOf_unary hY)).add (coordinate_ufam.at hY hI))

/-- Testing whether a candidate supplies a lower triangular coordinate is in P. -/
theorem keep_fp (hY : Y ∈ FP) (hI : UnaryFn I) : FPPred fun z => keep (Y z) (I z) := by
  let hc := FPPred.lt hI (columnCount_unary hY)
  let hp := parent_ufam.at hY hI
  let hs := child_ufam.at hY hI
  let hi := coordinate_ufam.at hY hI
  simpa only [keep, not_lt] using (FPPred.lt hI (candidateCount_unary hY)).and
    ((FPPred.lt hp hs).and
      ((hc.and (FPPred.lt hi hs).not).or (hc.not.and (FPPred.lt hp hi).not)))

/-- The indicator of retention is polynomial-time computable in unary. -/
theorem keepOne_ufam : UFam keepOne :=
  UFam.of fun hY hI => UnaryFn.ite (keep_fp hY hI) (UnaryFn.const 1) (UnaryFn.const 0)

/-- The number of updates is polynomial-time computable in unary. -/
theorem changeCount_unary (hY : Y ∈ FP) : UnaryFn fun z => changeCount (Y z) :=
  keepOne_ufam.bstart.at hY (candidateCount_unary hY)

/-- An update index can be converted to its candidate key in polynomial time. -/
theorem changeKey_ufam : UFam changeKey :=
  keepOne_ufam.bidx (candidateCount_unary (Y := fun z => z) id_mem_FP)

end Counting.OrderIncidenceCode
