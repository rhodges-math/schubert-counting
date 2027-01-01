module

public import SchubertCounting.Paper.CountingOrderIncidenceHolder
public import SchubertCounting.FPLinearAlgebra.FieldCode

/-!
# Encoding the affine incidence pencils

The constant matrix comes first, followed by the original letters and the
fresh letters, in row and extra-column order. Both kinds of square use this
alphabet. A row query has only original columns, whereas a price query also
has the fresh columns.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open Complexity LinearProgramming PrimeChart VecVer FPLinearAlgebra

/-- The first index of an extra column. -/
noncomputable def originalColumnCount (y : List Bool) : ℕ := changeCount y + nAl y

/-- The number of original letters in both chart groups. -/
noncomputable def originalLetterCount (y : List Bool) : ℕ := nPar y 0 + nPar y 1

/-- The number of coefficient matrices, including the constant matrix. -/
noncomputable def coefficientCount (y : List Bool) (d : ℕ) : ℕ :=
  originalLetterCount y + numLower (nOf y) * d + 1

/-- An entry of a characteristic-two affine coefficient matrix is one
precisely when its column supplies the constant, original, or fresh term. -/
def coefficientBit (y : List Bool) (d i j e l : ℕ) : Prop :=
  (j < originalColumnCount y ∧
    ((l = 0 ∧ constantEntry y i j e) ∨ (l ≠ 0 ∧ letterEntry y i j (l - 1)))) ∨
  (originalColumnCount y ≤ j ∧ j < originalColumnCount y + d ∧
    changeCount y ≤ i ∧
    l = originalLetterCount y + e * d + (j - originalColumnCount y) + 1)

variable {Y : List Bool → List Bool} {D I J E L S : List Bool → ℕ}

/-- The number of original columns is polynomial-time computable in unary. -/
theorem originalColumnCount_unary (hY : Y ∈ FP) :
    UnaryFn fun x => originalColumnCount (Y x) :=
  (changeCount_unary hY).add (alRk_ufam.at hY (numLower_unary (nOf_unary hY)))

/-- The number of original letters is polynomial-time computable in unary. -/
theorem originalLetterCount_unary (hY : Y ∈ FP) :
    UnaryFn fun x => originalLetterCount (Y x) :=
  (nPar_unary hY).add (nPar_unary hY)

/-- The number of coefficient matrices is polynomial-time computable in unary. -/
theorem coefficientCount_unary (hY : Y ∈ FP) (hD : UnaryFn D) :
    UnaryFn fun x => coefficientCount (Y x) (D x) :=
  ((originalLetterCount_unary hY).add ((numLower_unary (nOf_unary hY)).mul hD)).add
    (UnaryFn.const 1)

/-- Each coefficient bit is computable in polynomial time. -/
theorem coefficientBit_fp (hY : Y ∈ FP) (hD : UnaryFn D) (hI : UnaryFn I)
    (hJ : UnaryFn J) (hE : UnaryFn E) (hL : UnaryFn L) :
    FPPred fun x => coefficientBit (Y x) (D x) (I x) (J x) (E x) (L x) := by
  let hC := originalColumnCount_unary hY
  let hZero := FPPred.eq hL (UnaryFn.const 0)
  let hFresh := (((originalLetterCount_unary hY).add (hE.mul hD)).add (hJ.sub hC)).add
    (UnaryFn.const 1)
  exact ((FPPred.lt hJ hC).and ((hZero.and (constantEntry_fp hY hI hJ hE)).or
    (hZero.not.and (letterEntry_fp hY hI hJ (hL.sub (UnaryFn.const 1)))))).or
    ((FPPred.le hC hJ).and ((FPPred.lt hJ (hC.add hD)).and
      ((FPPred.le (changeCount_unary hY) hI).and (FPPred.eq hL hFresh))))

open Classical in
/-- The field code of one coefficient entry. -/
noncomputable def coefficientEntryS (F : FieldCode) (c y : List Bool) (d i j e l : ℕ) :
    List Bool :=
  if coefficientBit y d i j e l then F.one c else F.zero c

/-- Each coefficient entry is encoded in polynomial time. -/
theorem coefficientEntryS_FP {F : FieldCode} {C : List Bool → List Bool}
    (hC : C ∈ FP) (hY : Y ∈ FP) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hE : UnaryFn E) (hL : UnaryFn L) :
    (fun x => coefficientEntryS F (C x) (Y x) (D x) (I x) (J x) (E x) (L x)) ∈ FP := by
  classical
  exact FPPred.ite_mem_FP (coefficientBit_fp hY hD hI hJ hE hL)
    (mem_FP_comp hC F.one_FP) (mem_FP_comp hC F.zero_FP)

/-- Square coefficient matrix in row-major order. The selector specifies
the position read by each observation equation after the update rows. -/
noncomputable def coefficientMatrixS (F : FieldCode) (c y : List Bool) (d s l : ℕ)
    (obs : ℕ → ℕ) : List Bool :=
  (List.range (s * s)).flatMap fun t =>
    coefficientEntryS F c y d (t / s) (t % s) (obs (t / s - changeCount y)) l

/-- A coefficient matrix can be encoded in polynomial time. -/
theorem coefficientMatrixS_FP {F : FieldCode} {C : List Bool → List Bool}
    {obs : List Bool → ℕ → ℕ} (hC : C ∈ FP) (hY : Y ∈ FP) (hD : UnaryFn D)
    (hS : UnaryFn S) (hL : UnaryFn L) (hObs : UFam obs) :
    (fun x => coefficientMatrixS F (C x) (Y x) (D x) (S x) (L x) (obs x)) ∈ FP := by
  have hY' := fst_comp hY
  have hRow := UnaryFn.index.div hS.lift
  have hCol := UnaryFn.index.mod hS.lift
  have hObsIndex := hObs.at pairFst_mem_FP (hRow.sub (changeCount_unary hY'))
  exact flatMap_range_mem_FP' (hS.mul hS)
    (coefficientEntryS_FP (fst_comp hC) hY' hD.lift hRow hCol hObsIndex hL.lift)

/-- Coefficient matrices concatenated in letter order, with the constant first. -/
noncomputable def pencilS (F : FieldCode) (c y : List Bool) (d s : ℕ) (obs : ℕ → ℕ) :
    List Bool :=
  (List.range (coefficientCount y d)).flatMap fun l => coefficientMatrixS F c y d s l obs

end Counting.OrderIncidenceCode
