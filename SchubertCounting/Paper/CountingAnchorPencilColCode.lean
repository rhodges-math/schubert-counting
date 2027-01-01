module

public import SchubertCounting.Paper.CountingAnchorPencilCode

/-!
# Writing the pencil of Lemma 6.10 in polynomial time

From the codes of a triple and a label we write, in polynomial time, the coefficient matrices of
the pencil of Lemma 6.10 over a field of characteristic two, its rows `ρ_p` and its column `σ`.
The update square of the anchor equations occupies the indices `0, …, s - 1` and the unknown `D`
the index `s`. The coefficient matrices are numbered as in Theorem 6.12: the constant, the
letters `𝐗_1, …, 𝐗_g`, the letters `𝖱_1, …, 𝖱_M` of the anchor equations, then `𝐘_1, …, 𝐘_r`.

* `colPencilSize`: the size `s + 1`.
* `colBit`: the coefficient bits.
* `colPencilCode`, `colRowsCode`, `colColumnCode`: the pencil, the rows `ρ_p` for the lower
  positions in order, and the column `σ`.
-/

@[expose] public section

namespace Counting.AnchorColumn

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer
  AnchorPencil

/-- **The size of the pencil of Lemma 6.10**: the update unknowns, the initial unknowns and
`D`. -/
noncomputable def colPencilSize (y : List Bool) : ℕ := pencilSize y + 1

/-- **The coefficient bits of the pencil of Lemma 6.10** at letter number `l`, row `i` and column
`j`. Inside the update square the letters `0, …, g` and `g + M + 1, …` carry the coefficients
of the update square. The letter `g + 1 + a` has `1 = -1` in the column of `D` of the `a`th
anchor equation, and the constant has `1` in the equation prescribing `D`. -/
def colBit (y : List Bool) (l i j : ℕ) : Prop :=
  (i < pencilSize y ∧ j < pencilSize y ∧
    (l ≤ nPar y 0 ∧ coefficientBit y 0 i j (ancPos y (i - changeCount y)) l ∨
      nPar y 0 + nAl y < l ∧
        coefficientBit y 0 i j (ancPos y (i - changeCount y)) (l - nAl y))) ∨
  (i < pencilSize y ∧ j = pencilSize y ∧ nPar y 0 < l ∧ l ≤ nPar y 0 + nAl y ∧
    i = changeCount y + (l - nPar y 0 - 1)) ∨
  (i = pencilSize y ∧ j = pencilSize y ∧ l = 0)

open Classical in
/-- **The coefficient matrices of the pencil of Lemma 6.10**, constant first, each row by row. -/
noncomputable def colPencilCode (F : FieldCode) (c y : List Bool) : List Bool :=
  (List.range ((originalLetterCount y + nAl y + 1) * (colPencilSize y * colPencilSize y))).flatMap
    fun t =>
      if colBit y (t / (colPencilSize y * colPencilSize y))
          (t % (colPencilSize y * colPencilSize y) / colPencilSize y)
          (t % (colPencilSize y * colPencilSize y) % colPencilSize y)
      then F.one c else F.zero c

open Classical in
/-- **The rows `ρ_p`**: entry `i` of row `p` is one when the column `i` holds the final value
at `p`. -/
noncomputable def colRowsCode (F : FieldCode) (c y : List Bool) : List Bool :=
  (List.range (numLower (nOf y))).flatMap fun p => (List.range (colPencilSize y)).flatMap fun i =>
    if i < pencilSize y ∧ holder y (changeCount y) p = i + 1 then F.one c else F.zero c

open Classical in
/-- **The column `σ`** of the equation prescribing `D`. -/
noncomputable def colColumnCode (F : FieldCode) (c y : List Bool) : List Bool :=
  (List.range (colPencilSize y)).flatMap fun i =>
    if i = pencilSize y then F.one c else F.zero c

variable {F : FieldCode} {C Y : List Bool → List Bool}

/-- The size `s` of the pencil of Lemma 6.10 is a unary function. -/
theorem colPencilSize_unary (hY : Y ∈ FP) : UnaryFn fun x => colPencilSize (Y x) :=
  (pencilSize_unary hY).add (UnaryFn.const 1)

/-- The coefficient bits of the pencil of Lemma 6.10 are decided in polynomial time. -/
theorem colBit_fpPred (hY : Y ∈ FP) {L I J : List Bool → ℕ} (hL : UnaryFn L) (hI : UnaryFn I)
    (hJ : UnaryFn J) : FPPred fun x => colBit (Y x) (L x) (I x) (J x) := by
  have hs := pencilSize_unary hY
  have hg : UnaryFn fun x => nPar (Y x) 0 := nPar_unary hY
  have hM : UnaryFn fun x => nAl (Y x) := alRk_ufam.at hY (numLower_unary (nOf_unary hY))
  have hc := changeCount_unary hY
  have hObs := ancPos_ufam.at hY (hI.sub hc)
  have hB1 := coefficientBit_fp hY (UnaryFn.const 0) hI hJ hObs hL
  have hB2 := coefficientBit_fp hY (UnaryFn.const 0) hI hJ hObs (hL.sub hM)
  have p1 := (FPPred.lt hI hs).and ((FPPred.lt hJ hs).and
    (((FPPred.le hL hg).and hB1).or ((FPPred.lt (hg.add hM) hL).and hB2)))
  have p2 := (FPPred.lt hI hs).and ((FPPred.eq hJ hs).and ((FPPred.lt hg hL).and
    ((FPPred.le hL (hg.add hM)).and (FPPred.eq hI (hc.add ((hL.sub hg).sub (UnaryFn.const 1)))))))
  have p3 := (FPPred.eq hI hs).and ((FPPred.eq hJ hs).and (FPPred.eq hL (UnaryFn.const 0)))
  exact (p1.or (p2.or p3)).of_iff fun x => Iff.rfl

end Counting.AnchorColumn
