module

public import SchubertCounting.Paper.CountingPrimeChartNum

/-!
# The numbering of the coordinates of `H`, computed

The keys of the coordinates of `H` (`primeVarKey`) are the numbers `t < m` (anchors) and
`m + g n + i` with `i` in the support of the version made at step `g` (new coordinates):
`Counting.PrimeChart.vImg`, `Counting.PrimeChart.vImg_of`. Hence the number of a coordinate is
`vNum` of its key, the number of coordinates is `vNum` of the bound
(`Counting.PrimeChart.card_primeVar_of`), and the coordinate of number `ℓ` has the key `vKeyOf ℓ`.
Its row, the key of its version and the key of its row block are read from the key
(`Counting.PrimeChart.vRow`, `Counting.PrimeChart.vVer`, `Counting.PrimeChart.vBlk`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming Finset VecVer

attribute [local irreducible] nOf nPar cP csSt alPos

/-- The number `t = g n + i` is a new coordinate: `g < G` and `i` is in the support of the
version made at step `g`. -/
def nvOk (y : List Bool) (t : ℕ) : Prop :=
  t / nOf y < nPar y 1 ∧ csSt y (t / nOf y + 1) (cP y (t / nOf y) * nOf y + t % nOf y) = 1

/-- Being a new coordinate is decidable. -/
noncomputable instance (y : List Bool) : DecidablePred (nvOk y) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The number `t` is the key of a coordinate. -/
def vImg (y : List Bool) (t : ℕ) : Prop := t < nAl y ∨ (nAl y ≤ t ∧ nvOk y (t - nAl y))

/-- Being the key of a coordinate is decidable. -/
noncomputable instance (y : List Bool) : DecidablePred (vImg y) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- A bound for the keys of the coordinates. -/
noncomputable def vBound (y : List Bool) : ℕ := nAl y + nPar y 1 * nOf y

/-- The number of keys below `t`. -/
noncomputable def vNum (y : List Bool) (t : ℕ) : ℕ := ((range t).filter (vImg y)).card

/-- The key of the coordinate of number `ℓ`. -/
noncomputable def vKeyOf (y : List Bool) (ℓ : ℕ) : ℕ :=
  firstIdx (fun t => vImg y t ∧ vNum y t = ℓ) (vBound y)

/-- The row of the coordinate of key `t`. -/
noncomputable def vRow (y : List Bool) (t : ℕ) : ℕ :=
  if t < nAl y then posRow y (alPos y t) else (t - nAl y) % nOf y

/-- The key of the version of the coordinate of key `t`. -/
noncomputable def vVer (y : List Bool) (t : ℕ) : ℕ :=
  if t < nAl y then posCol y (alPos y t) else nOf y + (t - nAl y) / nOf y

/-- The key of the row block of the coordinate of key `t`. -/
noncomputable def vBlk (y : List Bool) (t : ℕ) : ℕ :=
  if t < nAl y then t else nAl y + (t - nAl y) / nOf y

/-! ### Polynomial time -/

variable {X : List Bool → List Bool} {I : List Bool → ℕ}

/-- The number of allowed positions is a polynomial-time number. -/
theorem nAl_unary (hX : X ∈ FP) : UnaryFn fun z => nAl (X z) :=
  alRk_ufam.at hX (numLower_unary (nOf_unary hX))

/-- Being a new coordinate is a polynomial-time predicate. -/
theorem nvOk_fpPred (hX : X ∈ FP) (hI : UnaryFn I) : FPPred fun z => nvOk (X z) (I z) :=
  (FPPred.lt (hI.div (nOf_unary hX)) (nPar_unary hX)).and (FPPred.eq
    (csSt_unary hX ((hI.div (nOf_unary hX)).add (UnaryFn.const 1))
      (((cP_ufam.at hX (hI.div (nOf_unary hX))).mul (nOf_unary hX)).add
        (hI.mod (nOf_unary hX)))) (UnaryFn.const 1))

/-- Being the key of a coordinate is a polynomial-time predicate. -/
theorem vImg_fpPred (hX : X ∈ FP) (hI : UnaryFn I) : FPPred fun z => vImg (X z) (I z) :=
  (FPPred.lt hI (nAl_unary hX)).or ((FPPred.le (nAl_unary hX) hI).and
    (nvOk_fpPred hX (hI.sub (nAl_unary hX))))

/-- The bound for the keys of the coordinates is a polynomial-time number. -/
theorem vBound_unary (hX : X ∈ FP) : UnaryFn fun z => vBound (X z) :=
  (nAl_unary hX).add ((nPar_unary hX).mul (nOf_unary hX))

/-- The numbers of keys below a bound form a polynomial-time family. -/
theorem vNum_ufam : UFam vNum :=
  UFam.of fun hX hI => unary_count' hI (vImg_fpPred (fst_comp hX) UnaryFn.index)

/-- The rows of the positions form a polynomial-time family. -/
theorem posRow_ufam : UFam posRow :=
  UFam.of fun hX hI => (posT_ufam.at hX hI).div (nOf_unary hX)

/-- The columns of the positions form a polynomial-time family. -/
theorem posCol_ufam : UFam posCol :=
  UFam.of fun hX hI => (posT_ufam.at hX hI).mod (nOf_unary hX)

end Counting.PrimeChart
