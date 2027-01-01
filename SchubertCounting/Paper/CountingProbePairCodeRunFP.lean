module

public import SchubertCounting.Paper.CountingProbePairCodeRun
public import SchubertCounting.Paper.CountingProbePairCodeStepFP
public import SchubertCounting.Paper.CountingProbePairCodeInitFP

/-!
# The run for one block on codes is computed in polynomial time

* `runFlagsS_FP`: the bits of an iteration.
* `runS_FP`: **the `W + 1` iterations for one block are computed in polynomial time** (a loop of
  polynomially many iterations on states of fixed polynomial length).
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming FixedJoin

variable {F : FieldCode}

/-- The bits of an iteration are computed in polynomial time. -/
theorem runFlagsS_FP {C : List Bool → List Bool} {M W T : List Bool → ℕ} (hC : C ∈ FP)
    (hM : UnaryFn M) (hW : UnaryFn W) (hT : UnaryFn T) :
    (fun q => runFlagsS (C q) (M q) (W q) (T q)) ∈ FP :=
  joinDigitFlagsS_FP (productDetCostExtendS_FP hC hW (UnaryFn.const 0) hM)
    (hW.add (UnaryFn.const 1)) (hT.sub (UnaryFn.const 1)) hM
    ((FPPred.eq hT (UnaryFn.const 0)).of_iff fun q => by simp)

variable {Z SX SY CX CY X : List Bool → List Bool}
variable {Mx My Hx Hy Bb P Q U W S Rr Cc : List Bool → ℕ}

/-- **The run for one block is computed in polynomial time.** -/
theorem runS_FP (hZ : Z ∈ FP) (hSX : SX ∈ FP) (hSY : SY ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hX : X ∈ FP) (hMx : UnaryFn Mx) (hMy : UnaryFn My) (hHx : UnaryFn Hx) (hHy : UnaryFn Hy)
    (hb : UnaryFn Bb) (hP : UnaryFn P) (hQ : UnaryFn Q) (hU : UnaryFn U) (hW : UnaryFn W)
    (hS : UnaryFn S) (hR : UnaryFn Rr) (hC : UnaryFn Cc) :
    (fun q => runS F (Z q) (SX q) (SY q) (CX q) (CY q) (X q) (Mx q) (My q) (Hx q) (Hy q) (Bb q)
      (P q) (Q q) (U q) (W q) (S q) (Rr q) (Cc q)) ∈ FP := by
  have hpp : (fun y : List Bool => pairFst (pairFst y)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hst : (fun y : List Bool => pairSnd (pairFst y)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have l := fun {f : List Bool → List Bool} (hf : f ∈ FP) => mem_FP_comp hpp hf
  have u := fun {f : List Bool → ℕ} (hf : UnaryFn f) => hf.comp hpp
  have hpq := hP.mul hQ
  have hlen : UnaryFn fun q => runStateLen F (Z q) (U q) (Bb q) (P q * Q q) :=
    hU.add (((hpq.mul ((UnaryFn.const 6).mul hb)).mul hpq).mul (F.w_unary.comp hZ))
  have hstep : (fun y => runStepS F (Z (pairFst (pairFst y))) (SX (pairFst (pairFst y)))
      (SY (pairFst (pairFst y))) (CX (pairFst (pairFst y))) (CY (pairFst (pairFst y)))
      (Mx (pairFst (pairFst y))) (My (pairFst (pairFst y))) (Hx (pairFst (pairFst y)))
      (Hy (pairFst (pairFst y))) (Bb (pairFst (pairFst y))) (P (pairFst (pairFst y)))
      (Q (pairFst (pairFst y))) (U (pairFst (pairFst y))) (W (pairFst (pairFst y)))
      (pairSnd y).length (pairSnd (pairFst y))) ∈ FP :=
    fitTo_mem_FP (hlen.comp hpp) (tblIterS_FP (F := F) (l hZ) (l hSX) (l hSY)
      (runFlagsS_FP (l hCX) (u hMx) (u hW) UnaryFn.idx)
      (runFlagsS_FP (l hCY) (u hMy) (u hW) UnaryFn.idx) hst (u hMx) (u hMy) (u hHx) (u hHy)
      (u hb) (u hP) (u hQ) (u hU)
      ((FPPred.eq UnaryFn.idx (UnaryFn.const 0)).of_iff fun q => by simp))
  have hinit := Cobham.appendFn_mem_FP (WordFn.zero hU).mem_FP
    (initWindowS_FP (F := F) hZ hX hS hP hQ ((UnaryFn.const 6).mul hb) hR hC)
  exact loopN_mem_FP hstep hinit (hW.add (UnaryFn.const 1)) hlen
    (fun _ _ _ _ => length_fitTo _ _)
    (fun q => by
      simp only [List.length_append, length_word, initWindowS, length_tblEntriesS, runStateLen])

end Counting.ProbePair
