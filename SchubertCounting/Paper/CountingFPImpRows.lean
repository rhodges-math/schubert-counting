module

public import SchubertCounting.Paper.CountingFPImpCode

/-!
# Assembling chain and reading-map codes

A candidate is appended to the list of retained chains. For the extension test the reading
maps use the current substitution on retained chains and one direction on the added chain.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

/-- The empty list of chains on codes. -/
def emptyRowsS (g N : ℕ) : List Bool :=
  ucode (N + 1) 0 ++ (List.range N).flatMap fun _ => emptyW g N

/-- The code of the empty list of chains. -/
theorem emptyRowsS_eq (g N : ℕ) : emptyRowsS g N = listCode g N [] := by
  simp [emptyRowsS, listCode, emptyW_eq]

/-- Appending one chain word to the list of chains on codes. -/
def appendWordS (g N : ℕ) (rows w : List Bool) : List Bool :=
  ucode (N + 1) (min (uval rows + 1) N) ++ (List.range N).flatMap fun i =>
    fitTo (N * (2 * g + 1)) (if i = uval rows then w else wordAt g N rows i)

/-- The width of the list of chain words after an append. -/
theorem length_appendWordS (g N : ℕ) (rows w : List Bool) :
    (appendWordS g N rows w).length = N + 1 + N * (N * (2 * g + 1)) := by
  unfold appendWordS
  rw [List.length_append, length_ucode ((min_le_right _ _).trans (Nat.le_succ _)),
    length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _]

/-- Appending the code of a word appends the word in the encoded list. -/
theorem appendWordS_listCode {g N : ℕ} (L : List (List (Fin g × Bool))) (hL : L.length < N)
    (w : List (Fin g × Bool)) :
    appendWordS g N (listCode g N L) (wordCode g N w) = listCode g N (L ++ [w]) := by
  unfold appendWordS
  rw [uval_listCode L hL.le, min_eq_left (Nat.succ_le_of_lt hL)]
  conv_rhs => unfold listCode
  rw [List.length_append, List.length_singleton]
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  by_cases hil : i = L.length
  · subst i
    rw [ite_eq_left rfl, fitTo_of_length (length_wordCode _ _ _)]
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right hil, wordAt_listCode L hL.le (List.mem_range.1 hi),
      fitTo_of_length (length_wordCode _ _ _)]
    congr 1
    simp only [List.getD_eq_getElem?_getD]
    by_cases hp : i < L.length
    · rw [List.getElem?_append_left hp]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hp),
        List.getElem?_eq_none (by simp; omega)]

/-- The reading maps that use the current matrix except at one designated chain. -/
def readTagsS (g N j d : ℕ) : List Bool :=
  (List.range N).flatMap fun k =>
    if k = j then ucode (2 * g + 1) d else ucode (2 * g + 1) 0

/-- The codes of the words of retained chains. -/
theorem chainRowsCode_retainedReads {e h : ℕ} (N : ℕ) (Rs : List (List (Direction e h))) :
    chainRowsCode N (retainedReads Rs) = listCode (e * (h * h)) N (Rs.map chainWord) := by
  simp [chainRowsCode, retainedReads, List.map_map, Function.comp_def]

/-- The codes of the reading maps of retained chains. -/
theorem chainTagsCode_retainedReads {e h : ℕ} (N : ℕ) (Rs : List (List (Direction e h))) :
    chainTagsCode N (retainedReads Rs) = readTagsS (e * (h * h)) N Rs.length 0 := by
  unfold chainTagsCode readTagsS
  refine List.flatMap_congr fun k _ => ?_
  rw [retainedReads, List.getElem?_map]
  cases Rs[k]? <;> simp [chainTagVal]

/-- Only the appended chain is read through a direction. -/
theorem chainTagsCode_append {e h : ℕ} (N : ℕ) (Rs : List (List (Direction e h)))
    (js : List (Direction e h)) (d : Direction e h) :
    chainTagsCode N (retainedReads Rs ++ [(js, some d)]) =
      readTagsS (e * (h * h)) N Rs.length (letIdx (dirLetter d) + 1) := by
  unfold chainTagsCode readTagsS
  refine List.flatMap_congr fun k _ => ?_
  have hl : (retainedReads Rs).length = Rs.length := List.length_map ..
  by_cases hk : k < Rs.length
  · rw [List.getElem?_append_left (by rwa [hl]), retainedReads, List.getElem?_map]
    cases Rs[k]? <;> simp [hk.ne, chainTagVal]
  · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
    by_cases he : k = Rs.length
    · simp [he, chainTagVal]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [he, chainTagVal]

/-- The empty list of chain words can be written in polynomial time. -/
theorem emptyRowsS_FP {G N : List Bool → ℕ} (hG : UnaryFn G) (hN : UnaryFn N) :
    (fun q => emptyRowsS (G q) (N q)) ∈ FP := by
  unfold emptyRowsS
  exact Cobham.appendFn_mem_FP (ucode_FP (hN.add (UnaryFn.const 1)) (UnaryFn.const 0))
    (flatMap_range_mem_FP' hN (emptyW_FP (hG.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP)))

/-- Appending a chain word is polynomial-time. -/
theorem appendWordS_FP {G N : List Bool → ℕ} {Rows W : List Bool → List Bool}
    (hG : UnaryFn G) (hN : UnaryFn N) (hRows : Rows ∈ FP) (hW : W ∈ FP) :
    (fun q => appendWordS (G q) (N q) (Rows q) (W q)) ∈ FP := by
  have hG' := hG.comp pairFst_mem_FP
  have hN' := hN.comp pairFst_mem_FP
  have hRows' := mem_FP_comp pairFst_mem_FP hRows
  have hwidth := hN'.mul (((UnaryFn.const 2).mul hG').add (UnaryFn.const 1))
  unfold appendWordS
  refine Cobham.appendFn_mem_FP
    (ucode_FP (hN.add (UnaryFn.const 1)) (((uval_unary hRows).add (UnaryFn.const 1)).min hN))
    (flatMap_range_mem_FP' hN ?_)
  exact fitTo_mem_FP hwidth (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (uval_unary hRows'))
    (mem_FP_comp pairFst_mem_FP hW) (wordAt_FP hG' hN' hRows' UnaryFn.idx))

/-- Writing the reading-map codes is polynomial-time. -/
theorem readTagsS_FP {G N I D : List Bool → ℕ} (hG : UnaryFn G) (hN : UnaryFn N)
    (hI : UnaryFn I) (hD : UnaryFn D) : (fun q => readTagsS (G q) (N q) (I q) (D q)) ∈ FP := by
  have hw := (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).comp pairFst_mem_FP
  unfold readTagsS
  exact flatMap_range_mem_FP' hN
    (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (hI.comp pairFst_mem_FP))
      (ucode_FP hw (hD.comp pairFst_mem_FP)) (ucode_FP hw (UnaryFn.const 0)))

end FPNormRank

end Counting
