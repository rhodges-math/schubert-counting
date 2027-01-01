module

public import SchubertCounting.Paper.CountingOrderIncidenceCoeffSpec
public import SchubertCounting.Paper.CountingOrderIncidenceHolderSpec
public import SchubertCounting.Paper.CountingPrimeChartAnc

/-!
# Writing the anchor pencil (Lemma 6.10, in polynomial time)

From the codes of a triple and a label we write, in polynomial time, the coefficient matrices of
the anchor pencil of Lemma 6.10 over a field of characteristic two, the rows `ρ_p` and the
columns `σ_a`. The input is read through `primeOf x = (x, [])`, the input format of the
coefficient, holder and anchor readers.

* `pencilCode`: the constant matrix, then the letters of the two charts, each row by row.
* `rowsCode`: the rows `ρ_p`, for the lower positions in order.
* `columnCode`: the column `σ_a` of the `a`th initial unknown.
-/

@[expose] public section

namespace Counting.AnchorPencil

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer

/-- The input format of the coefficient, holder and anchor readers. -/
def primeOf (x : List Bool) : List Bool := pair x []

/-- The input format `primeOf` is computable in polynomial time. -/
theorem primeOf_mem_FP : primeOf ∈ FP := mem_FP_pair id_mem_FP (constFn_mem_FP [])

/-- The size `s` of the anchor pencil: the update unknowns and the initial unknowns. -/
noncomputable def pencilSize (y : List Bool) : ℕ := changeCount y + nAl y

/-- The pencil size is a polynomial-time unary function of a polynomial-time input. -/
theorem pencilSize_unary {Y : List Bool → List Bool} (hY : Y ∈ FP) :
    UnaryFn fun x => pencilSize (Y x) :=
  (changeCount_unary hY).add (alRk_ufam.at hY (numLower_unary (nOf_unary hY)))

open Classical in
/-- **The coefficient matrices of the anchor pencil**, constant first, each row by row. The
observation in row `i ≥ S` reads the anchor of the `(i - S)`th source position. -/
noncomputable def pencilCode (F : FieldCode) (c y : List Bool) : List Bool :=
  (List.range ((originalLetterCount y + 1) * (pencilSize y * pencilSize y))).flatMap fun t =>
    if coefficientBit y 0 (t % (pencilSize y * pencilSize y) / pencilSize y)
        (t % (pencilSize y * pencilSize y) % pencilSize y)
        (ancPos y (t % (pencilSize y * pencilSize y) / pencilSize y - changeCount y))
        (t / (pencilSize y * pencilSize y))
    then F.one c else F.zero c

open Classical in
/-- **The rows `ρ_p`**: entry `i` of row `p` is one when the column `i` holds the final value
at `p`. -/
noncomputable def rowsCode (F : FieldCode) (c y : List Bool) : List Bool :=
  (List.range (numLower (nOf y))).flatMap fun p => (List.range (pencilSize y)).flatMap fun i =>
    if holder y (changeCount y) p = i + 1 then F.one c else F.zero c

open Classical in
/-- **The column `σ_a`** of the equation prescribing the `a`th initial unknown. -/
noncomputable def columnCode (F : FieldCode) (c y : List Bool) (a : ℕ) : List Bool :=
  (List.range (pencilSize y)).flatMap fun i =>
    if i = changeCount y + a then F.one c else F.zero c

variable {F : FieldCode} {C Y : List Bool → List Bool}

/-- The coefficient matrices of the anchor pencil are written in polynomial time. -/
theorem pencilCode_FP (hC : C ∈ FP) (hY : Y ∈ FP) : (fun x => pencilCode F (C x) (Y x)) ∈ FP := by
  classical
  have hY' := fst_comp hY
  have hs := pencilSize_unary hY'
  have hss := hs.mul hs
  have hRow := (UnaryFn.index.mod hss).div hs
  have hCol := (UnaryFn.index.mod hss).mod hs
  have hObs := ancPos_ufam.at hY' (hRow.sub (changeCount_unary hY'))
  have hL := UnaryFn.index.div hss
  exact flatMap_range_mem_FP' (((originalLetterCount_unary hY).add (UnaryFn.const 1)).mul
      ((pencilSize_unary hY).mul (pencilSize_unary hY)))
    (FPPred.ite_mem_FP (coefficientBit_fp hY' (UnaryFn.const 0) hRow hCol hObs hL)
      (mem_FP_comp (fst_comp hC) F.one_FP) (mem_FP_comp (fst_comp hC) F.zero_FP))

/-- The rows `ρ_p` are written in polynomial time. -/
theorem rowsCode_FP (hC : C ∈ FP) (hY : Y ∈ FP) : (fun x => rowsCode F (C x) (Y x)) ∈ FP := by
  classical
  have hY' := fst_comp hY
  have hY'' := fst_comp hY'
  refine flatMap_range_mem_FP' (numLower_unary (nOf_unary hY)) ?_
  refine flatMap_range_mem_FP' (pencilSize_unary hY') ?_
  exact FPPred.ite_mem_FP (FPPred.eq (holder_unary hY'' (changeCount_unary hY'')
      UnaryFn.index.lift) (UnaryFn.index.add (UnaryFn.const 1)))
    (mem_FP_comp (fst_comp (fst_comp hC)) F.one_FP)
    (mem_FP_comp (fst_comp (fst_comp hC)) F.zero_FP)

/-- The column `σ_a` is written in polynomial time. -/
theorem columnCode_FP (hC : C ∈ FP) (hY : Y ∈ FP) {A : List Bool → ℕ} (hA : UnaryFn A) :
    (fun x => columnCode F (C x) (Y x) (A x)) ∈ FP := by
  classical
  have hY' := fst_comp hY
  exact flatMap_range_mem_FP' (pencilSize_unary hY)
    (FPPred.ite_mem_FP (FPPred.eq UnaryFn.index ((changeCount_unary hY').add hA.lift))
      (mem_FP_comp (fst_comp hC) F.one_FP) (mem_FP_comp (fst_comp hC) F.zero_FP))

end Counting.AnchorPencil
