module

public import SchubertCounting.Paper.CountingOrderIncidenceRecords
public import SchubertCounting.Paper.CountingAnchorPencilCode

/-!
# The updates of `Lin(Σ)`, read in polynomial time

From the code `y` of a triple we read the updates of Construction 6.4 for the ordered
factorizations of the two charts. A candidate is a factor and a coordinate `k`: the candidates
`t < n m_F` are those of step (i), factor `t / n`, the others those of step (ii), factor
`(t - n m_F) / n`, both with `k = t mod n`. The kept candidates are the updates, in order.

* `linKeep`, `linCount`, `linKey`: the kept candidates, their number and the candidate of each
  update.
* `linTgt`, `linSrc`, `linLet`: the keys of the two positions and the number of the letter.
* `linTgtIdx`, `linSrcIdx`: the indices of the two positions of an update.
* `linHolder`: the number of the symbol `hold U t p`, by a search over the preceding updates.

All are polynomial-time numbers.
-/

@[expose] public section

namespace Counting.LinearizeCode

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer

/-- The number `n m_F` of candidates of step (i). -/
noncomputable def rowCands (y : List Bool) : ℕ := nOf y * nPar y 0

/-- The number `n (m_F + m_G)` of candidates. -/
noncomputable def linCands (y : List Bool) : ℕ := rowCands y + nOf y * nPar y 1

/-- The offset of a candidate in its step. -/
noncomputable def linOff (y : List Bool) (t : ℕ) : ℕ :=
  if t < rowCands y then t else t - rowCands y

/-- The factor of a candidate, in its chart. -/
noncomputable def linPar (y : List Bool) (t : ℕ) : ℕ := linOff y t / nOf y

/-- The coordinate `k` of a candidate. -/
noncomputable def linCo (y : List Bool) (t : ℕ) : ℕ := linOff y t % nOf y

/-- The first entry `cᵢ` of the position of the factor of a candidate. -/
noncomputable def linHi (y : List Bool) (t : ℕ) : ℕ :=
  if t < rowCands y then shR y 0 (linPar y t) else shR y 1 (linPar y t)

/-- The second entry `pᵢ` of the position of the factor of a candidate. -/
noncomputable def linLo (y : List Bool) (t : ℕ) : ℕ :=
  if t < rowCands y then shC y 0 (linPar y t) else shC y 1 (linPar y t)

/-- A candidate is an update: `pᵢ < cᵢ`, and `k ≤ pᵢ` in step (i), `cⱼ ≤ k` in step (ii). -/
def linKeep (y : List Bool) (t : ℕ) : Prop :=
  linLo y t < linHi y t ∧
    ((t < rowCands y ∧ linCo y t ≤ linLo y t) ∨ (¬ t < rowCands y ∧ linHi y t ≤ linCo y t))

/-- Being an update is decidable. -/
noncomputable instance (y : List Bool) : DecidablePred (linKeep y) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- One at an update and zero at the other candidates. -/
noncomputable def linKeepOne (y : List Bool) (t : ℕ) : ℕ := if linKeep y t then 1 else 0

/-- The number of updates. -/
noncomputable def linCount (y : List Bool) : ℕ := bstart (linKeepOne y) (linCands y)

/-- The candidate of the update `k`. -/
noncomputable def linKey (y : List Bool) (k : ℕ) : ℕ := bidx (linKeepOne y) (linCands y) k

/-- The key of the position replaced by a candidate. -/
noncomputable def linTgt (y : List Bool) (t : ℕ) : ℕ :=
  if t < rowCands y then linHi y t * nOf y + linCo y t else linCo y t * nOf y + linLo y t

/-- The key of the other position read by a candidate. -/
noncomputable def linSrc (y : List Bool) (t : ℕ) : ℕ :=
  if t < rowCands y then linLo y t * nOf y + linCo y t else linCo y t * nOf y + linHi y t

/-- The number of the letter of a candidate: `i` for `xᵢ`, `m_F + j` for `yⱼ`. -/
noncomputable def linLet (y : List Bool) (t : ℕ) : ℕ :=
  if t < rowCands y then linPar y t else nPar y 0 + linPar y t

/-- The index of the position replaced by the update `k`. -/
noncomputable def linTgtIdx (y : List Bool) (k : ℕ) : ℕ := prk (nOf y) (linTgt y (linKey y k))

/-- The index of the other position read by the update `k`. -/
noncomputable def linSrcIdx (y : List Bool) (k : ℕ) : ℕ := prk (nOf y) (linSrc y (linKey y k))

/-- How far back the last of the first `t` updates replacing the position of index `e` is. -/
noncomputable def linOffset (y : List Bool) (t e : ℕ) : ℕ :=
  firstIdx (fun j => linTgtIdx y (t - 1 - j) = e) t

/-- **The number of the symbol** in the position of index `e` after `t` updates: `N + k` for the
last update `k < t` replacing it, and `e` if there is none. -/
noncomputable def linHolder (y : List Bool) (t e : ℕ) : ℕ :=
  if linOffset y t e < t then numLower (nOf y) + (t - 1 - linOffset y t e) else e

/-! ### Polynomial time -/

variable {Y : List Bool → List Bool} {T E : List Bool → ℕ}

/-- The number of candidates of step (i) is polynomial-time computable in unary. -/
theorem rowCands_unary (hY : Y ∈ FP) : UnaryFn fun z => rowCands (Y z) :=
  (nOf_unary hY).mul (nPar_unary hY)

/-- The number of candidates is polynomial-time computable in unary. -/
theorem linCands_unary (hY : Y ∈ FP) : UnaryFn fun z => linCands (Y z) :=
  (rowCands_unary hY).add ((nOf_unary hY).mul (nPar_unary hY))

/-- The offsets are polynomial-time computable in unary. -/
theorem linOff_ufam : UFam linOff :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (rowCands_unary hY)) hI
    (hI.sub (rowCands_unary hY))

/-- The factors are polynomial-time computable in unary. -/
theorem linPar_ufam : UFam linPar :=
  UFam.of fun hY hI => (linOff_ufam.at hY hI).div (nOf_unary hY)

/-- The coordinates are polynomial-time computable in unary. -/
theorem linCo_ufam : UFam linCo :=
  UFam.of fun hY hI => (linOff_ufam.at hY hI).mod (nOf_unary hY)

/-- The first entries of the positions are polynomial-time computable in unary. -/
theorem linHi_ufam : UFam linHi :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (rowCands_unary hY))
    ((shR_ufam (k := 0)).at hY (linPar_ufam.at hY hI))
    ((shR_ufam (k := 1)).at hY (linPar_ufam.at hY hI))

/-- The second entries of the positions are polynomial-time computable in unary. -/
theorem linLo_ufam : UFam linLo :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (rowCands_unary hY))
    ((shC_ufam (k := 0)).at hY (linPar_ufam.at hY hI))
    ((shC_ufam (k := 1)).at hY (linPar_ufam.at hY hI))

/-- Testing whether a candidate is an update is in polynomial time. -/
theorem linKeep_fp {I : List Bool → ℕ} (hY : Y ∈ FP) (hI : UnaryFn I) :
    FPPred fun z => linKeep (Y z) (I z) := by
  let hc := FPPred.lt hI (rowCands_unary hY)
  let hh := linHi_ufam.at hY hI
  let hl := linLo_ufam.at hY hI
  let hk := linCo_ufam.at hY hI
  exact (FPPred.lt hl hh).and ((hc.and (FPPred.le hk hl)).or (hc.not.and (FPPred.le hh hk)))

/-- The indicator of the updates is polynomial-time computable in unary. -/
theorem linKeepOne_ufam : UFam linKeepOne :=
  UFam.of fun hY hI => UnaryFn.ite (linKeep_fp hY hI) (UnaryFn.const 1) (UnaryFn.const 0)

/-- The number of updates is polynomial-time computable in unary. -/
theorem linCount_unary (hY : Y ∈ FP) : UnaryFn fun z => linCount (Y z) :=
  linKeepOne_ufam.bstart.at hY (linCands_unary hY)

/-- The candidate of an update is polynomial-time computable in unary. -/
theorem linKey_ufam : UFam linKey :=
  linKeepOne_ufam.bidx (linCands_unary (Y := fun z => z) id_mem_FP)

/-- The keys of the replaced positions are polynomial-time computable in unary. -/
theorem linTgt_ufam : UFam linTgt :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (rowCands_unary hY))
    (((linHi_ufam.at hY hI).mul (nOf_unary hY)).add (linCo_ufam.at hY hI))
    (((linCo_ufam.at hY hI).mul (nOf_unary hY)).add (linLo_ufam.at hY hI))

/-- The keys of the positions read are polynomial-time computable in unary. -/
theorem linSrc_ufam : UFam linSrc :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (rowCands_unary hY))
    (((linLo_ufam.at hY hI).mul (nOf_unary hY)).add (linCo_ufam.at hY hI))
    (((linCo_ufam.at hY hI).mul (nOf_unary hY)).add (linHi_ufam.at hY hI))

/-- The numbers of the letters are polynomial-time computable in unary. -/
theorem linLet_ufam : UFam linLet :=
  UFam.of fun hY hI => UnaryFn.ite (FPPred.lt hI (rowCands_unary hY)) (linPar_ufam.at hY hI)
    ((nPar_unary hY).add (linPar_ufam.at hY hI))

/-- The indices of the replaced positions are polynomial-time computable in unary. -/
theorem linTgtIdx_ufam : UFam linTgtIdx :=
  UFam.of fun hY hI => prk_unary (nOf_unary hY) (linTgt_ufam.at hY (linKey_ufam.at hY hI))

/-- The indices of the positions read are polynomial-time computable in unary. -/
theorem linSrcIdx_ufam : UFam linSrcIdx :=
  UFam.of fun hY hI => prk_unary (nOf_unary hY) (linSrc_ufam.at hY (linKey_ufam.at hY hI))

/-- The backward search is polynomial-time computable in unary. -/
theorem linOffset_unary (hY : Y ∈ FP) (hT : UnaryFn T) (hE : UnaryFn E) :
    UnaryFn fun z => linOffset (Y z) (T z) (E z) := by
  let hPrev := ((hT.comp pairFst_mem_FP).sub (UnaryFn.const 1)).sub UnaryFn.index
  exact UnaryFn.firstIdx_of_iff (p := fun z j => linTgtIdx (Y z) (T z - 1 - j) = E z)
    hT (FPPred.eq (linTgtIdx_ufam.at (fst_comp hY) hPrev) (hE.comp pairFst_mem_FP))
    fun z j _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The numbers of the symbols are polynomial-time computable in unary. -/
theorem linHolder_unary (hY : Y ∈ FP) (hT : UnaryFn T) (hE : UnaryFn E) :
    UnaryFn fun z => linHolder (Y z) (T z) (E z) := by
  let hOff := linOffset_unary hY hT hE
  exact UnaryFn.ite (FPPred.lt hOff hT)
    ((numLower_unary (nOf_unary hY)).add ((hT.sub (UnaryFn.const 1)).sub hOff)) hE

end Counting.LinearizeCode
