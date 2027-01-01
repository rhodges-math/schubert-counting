module

public import SchubertCounting.Paper.CountingFPOrderSystem

/-!
# Writing leveled system codes in polynomial time

The size of a leveled system is the product of the number of canonical states and the number
of levels. The code is written entry by entry.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open FPLinearAlgebra LinearProgramming Complexity

variable (F : FieldCode)

/-- One bordered entry of the leveled system is computed in polynomial time. -/
theorem layerEntryS_FP {Z A X M : List Bool → List Bool} {W G D L B I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hX : X ∈ FP) (hM : M ∈ FP)
    (hW : UnaryFn W) (hG : UnaryFn G) (hD : UnaryFn D) (hL : UnaryFn L)
    (hB : UnaryFn B) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => layerEntryS F (Z q) (W q) (G q) (D q) (L q) (A q) (X q) (M q)
      (B q) (I q) (J q)) ∈ FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hb := hL.add h1
  have hn := (uval_unary hX).mul hb
  have hi := hI.div hb
  have hj := hJ.div hb
  have hs := hI.mod hb
  have ht := hJ.mod hb
  have hzero := F.zero_FP' hZ
  have hone := F.one_FP' hZ
  unfold layerEntryS
  exact FPPred.ite_mem_FP (FPPred.lt hI hn)
    (FPPred.ite_mem_FP (FPPred.lt hJ hn)
      (FPPred.ite_mem_FP (FPPred.eq hB h0) (FPPred.ite_mem_FP (FPPred.eq hI hJ) hone hzero)
        (layerTransS_FP F hZ hA hX hW hG hD (hB.sub h1) hi hj hs ht))
      (FPPred.ite_mem_FP (FPPred.eq hB h0)
        (layerTermS_FP F hZ hA hX hM hW hG hD hi hs (hJ.sub hn)) hzero))
    (FPPred.ite_mem_FP ((FPPred.lt hJ hn).and (FPPred.eq hB h0))
      (layerStartS_FP F hZ hA hX hW hG hD hj ht) hzero)

/-- **The code of the leveled system is written in polynomial time.** -/
theorem layerSystemS_FP {Z A X M : List Bool → List Bool} {W G D L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hX : X ∈ FP) (hM : M ∈ FP)
    (hW : UnaryFn W) (hG : UnaryFn G) (hD : UnaryFn D) (hL : UnaryFn L) :
    (fun q => layerSystemS F (Z q) (W q) (G q) (D q) (L q) (A q) (X q) (M q)) ∈ FP := by
  have h1 := UnaryFn.const 1
  have hL' := hL.add h1
  have hn := (uval_unary hX).mul hL'
  have hq := hn.add hL'
  have hb := (hn.add h1).mul hq
  have hq' := hq.comp pairFst_mem_FP
  have hb' := hb.comp pairFst_mem_FP
  have hr := (UnaryFn.idx.mod hb').div hq'
  have hc := (UnaryFn.idx.mod hb').mod hq'
  unfold layerSystemS
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add h1).mul hb)
    (layerEntryS_FP F (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hA)
      (mem_FP_comp pairFst_mem_FP hX) (mem_FP_comp pairFst_mem_FP hM)
      (hW.comp pairFst_mem_FP) (hG.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
      (hL.comp pairFst_mem_FP) (UnaryFn.idx.div hb') hr hc)

end SkewFP

end Counting
