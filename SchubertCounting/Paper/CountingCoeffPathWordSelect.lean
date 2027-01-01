module

public import SchubertCounting.Paper.CountingFPCanonWord
public import SchubertCounting.Paper.CountingFPOptNormalizeSysFP

/-!
# Selecting original paths by rank indices

The rank panel selects a minor. Its row and column indices select words from the
original lists, so no intermediate rational expressions enter the returned paths.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming SkewFields SkewFP CanonFP FPNormRank OptFP

/-- Pack the selected words while retaining the original word and list capacity. -/
def coeffSelectWordListS (g d count : ℕ) (paths : List Bool) (pick : ℕ → ℕ) : List Bool :=
  ucode (d + 1) (min count d) ++ (List.range d).flatMap fun i =>
    if i < count then wordAt g d paths (pick i) else emptyW g d

/-- A selection of the list of paths gives their exact packed codes. -/
theorem coeffSelectWordListS_eq {g d : ℕ}
    (paths picked : List (Word (Fin g))) (hPaths : paths.length ≤ d) (hPicked : picked.length ≤ d)
    (pick : ℕ → ℕ) (hI : ∀ i < picked.length, pick i < paths.length)
    (hPick : ∀ i < picked.length, paths.getD (pick i) [] = picked.getD i []) :
    coeffSelectWordListS g d picked.length (listCode g d paths) pick = listCode g d picked := by
  unfold coeffSelectWordListS
  rw [min_eq_left hPicked]
  conv_rhs => unfold listCode
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  by_cases h : i < picked.length
  · rw [ite_eq_left h, wordAt_listCode paths hPaths ((hI i h).trans_le hPaths), hPick i h]
  · rw [ite_eq_right h, emptyW_eq]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

/-- Reading the selected words is polynomial-time. -/
theorem coeffSelectWordListS_FP {G D B : List Bool → ℕ} {X : List Bool → List Bool}
    {pick : List Bool → ℕ → ℕ} (hG : UnaryFn G) (hD : UnaryFn D) (hB : UnaryFn B)
    (hX : X ∈ FP) (hPick : UnaryFn fun w => pick (pairFst w) (pairSnd w).length) :
    (fun w => coeffSelectWordListS (G w) (D w) (B w) (X w) (pick w)) ∈ FP := by
  have hEmpty := emptyW_FP hG.lift hD.lift
  have hWords := wordAt_FP hG.lift hD.lift (mem_FP_comp pairFst_mem_FP hX) hPick
  exact Cobham.appendFn_mem_FP
    (ucode_FP (hD.add (UnaryFn.const 1)) (hB.min hD))
    (flatMap_range_mem_FP' hD
      (FPPred.ite_mem_FP (FPPred.lt UnaryFn.idx hB.lift) hWords hEmpty))

variable {F : FieldCode} {G D : List Bool → ℕ} {a : (z : List Bool) → Fin (G z) → ℤ}
    (O : CanonOps F G D a)

/-- Select the path columns of a full-rank minor of the source panel. -/
def coeffPathSelectColumnsS (z panel paths : List Bool) (g d m p q : ℕ) : List Bool :=
  coeffSelectWordListS g d (normalizeBasisRankS O z panel m p q) paths
    (colPivotSysIdx O z panel m p q)

/-- Select the path rows of a full-rank minor of the target panel. -/
def coeffPathSelectRowsS (z panel paths : List Bool) (g d m p q : ℕ) : List Bool :=
  coeffSelectWordListS g d (normalizeBasisRankS O z panel m p q) paths
    (normalizeBasisRowS O z panel m p q)

end Counting
