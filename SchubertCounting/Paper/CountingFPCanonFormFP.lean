module

public import SchubertCounting.Paper.CountingFPCanonForm

/-!
# Polynomial time of the full canonical form

Sorting the canonical words uses bounded counts and searches. Each coordinate calculation is
a field solve, and the final representation is assembled by bounded ranges of field operations.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

variable {F : FieldCode} {Z S C Y : List Bool → List Bool}
  {G Rr Dd I J : List Bool → ℕ} {cmp : List Bool → WordCmp}

private theorem ltS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G)
    (hD : UnaryFn Dd) (hC : C ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    FPPred fun q => ltS (cmp (Z q)) (G q) (Dd q) (C q) (I q) (J q) = true :=
  hcmp hZ hG hD (wordAt_FP hG hD hC hI) (wordAt_FP hG hD hC hJ)

private theorem rkB_unary (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G)
    (hD : UnaryFn Dd) (hC : C ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun q => rkB (ltS (cmp (Z q)) (G q) (Dd q) (C q)) (uval (C q)) (I q) := by
  refine (UnaryFn.count (uval_unary hC)
    (ltS_FP hcmp (mem_FP_comp pairFst_mem_FP hZ) (hG.comp pairFst_mem_FP)
      (hD.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hC)
      UnaryFn.idx (hI.comp pairFst_mem_FP))).of_eq fun q => ?_
  simp [rkB, cntB]

private theorem sIdxB_unary (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G)
    (hD : UnaryFn Dd) (hC : C ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun q => sIdxB (ltS (cmp (Z q)) (G q) (Dd q) (C q)) (uval (C q)) (I q) := by
  refine UnaryFn.firstIdx_of_iff (uval_unary hC)
    (FPPred.eq (rkB_unary hcmp (mem_FP_comp pairFst_mem_FP hZ)
      (hG.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP hC) UnaryFn.idx) (hI.comp pairFst_mem_FP)) fun q j _ => ?_
  simp

private theorem slotW_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G)
    (hD : UnaryFn Dd) (hC : C ∈ FP) (hI : UnaryFn I) :
    (fun q => slotW (cmp (Z q)) (G q) (Dd q) (C q) (I q)) ∈ FP :=
  wordAt_FP hG hD hC (sIdxB_unary hcmp hZ hG hD hC hI)

private theorem wordsS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G)
    (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => wordsS (cmp (Z q)) (G q) (Dd q) (C q)) ∈ FP := by
  have hC' := mem_FP_comp pairFst_mem_FP hC
  have hG' := hG.comp pairFst_mem_FP
  have hD' := hD.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' hD
    (FPPred.ite_mem_FP (FPPred.lt UnaryFn.idx (uval_unary hC'))
      (slotW_FP hcmp (mem_FP_comp pairFst_mem_FP hZ) hG' hD' hC' UnaryFn.idx)
      (emptyW_FP hG' hD'))

private theorem bMatS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => bMatS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hS' := mem_FP_comp pairFst_mem_FP hS
  have hC' := mem_FP_comp pairFst_mem_FP hC
  have hG' := hG.comp pairFst_mem_FP
  have hD' := hD.comp pairFst_mem_FP
  have hc := uval_unary hC'
  exact flatMap_range_mem_FP' (hR.mul (uval_unary hC))
    (blockOf_mem_FP (F.w_unary.comp hZ')
      (vecS_FP hZ' hS' hG' (hR.comp pairFst_mem_FP) hD'
        (slotW_FP hcmp hZ' hG' hD' hC' (UnaryFn.idx.mod hc))) (UnaryFn.idx.div hc))

private theorem coordS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) (hY : Y ∈ FP) :
    (fun q => coordS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q) (Y q)) ∈ FP :=
  drop_mem_FP (F.solveS_FP hZ (bMatS_FP hcmp hZ hS hG hR hD hC)
    (vecS_FP hZ hS hG hR hD hY) hR (uval_unary hC)) (UnaryFn.const 1)

private theorem startS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => startS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hG' := hG.comp pairFst_mem_FP
  have hD' := hD.comp pairFst_mem_FP
  have hC' := mem_FP_comp pairFst_mem_FP hC
  exact flatMap_range_mem_FP' hD
    (FPPred.ite_mem_FP (FPPred.lt UnaryFn.idx (uval_unary hC'))
      (blockOf_mem_FP (F.w_unary.comp hZ')
        (coordS_FP hcmp hZ' (mem_FP_comp pairFst_mem_FP hS) hG' (hR.comp pairFst_mem_FP)
          hD' hC' (emptyW_FP hG' hD')) UnaryFn.idx)
      (F.zero_FP' hZ'))

private theorem transS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => transS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hG' := hG.comp pairFst_mem_FP
  have hD' := hD.comp pairFst_mem_FP
  have hDD' := hD'.mul hD'
  have hC' := mem_FP_comp pairFst_mem_FP hC
  have hc := uval_unary hC'
  have hi := (UnaryFn.idx.mod hDD').div hD'
  have hj := (UnaryFn.idx.mod hDD').mod hD'
  exact flatMap_range_mem_FP' (((UnaryFn.const 2).mul hG).mul (hD.mul hD))
    (FPPred.ite_mem_FP ((FPPred.lt hi hc).and (FPPred.lt hj hc))
      (blockOf_mem_FP (F.w_unary.comp hZ')
        (coordS_FP hcmp hZ' (mem_FP_comp pairFst_mem_FP hS) hG' (hR.comp pairFst_mem_FP)
          hD' hC' (appS_FP hG' hD' (slotW_FP hcmp hZ' hG' hD' hC' hi)
            (UnaryFn.idx.div hDD'))) hj)
      (F.zero_FP' hZ'))

private theorem termS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => termS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hZ₂ := mem_FP_comp pairFst_mem_FP hZ'
  have hS' := mem_FP_comp pairFst_mem_FP hS
  have hS₂ := mem_FP_comp pairFst_mem_FP hS'
  have hG' := hG.comp pairFst_mem_FP
  have hG₂ := hG'.comp pairFst_mem_FP
  have hR' := hR.comp pairFst_mem_FP
  have hR₂ := hR'.comp pairFst_mem_FP
  have hD' := hD.comp pairFst_mem_FP
  have hC' := mem_FP_comp pairFst_mem_FP hC
  have hword := slotW_FP hcmp hZ' hG' hD' hC' UnaryFn.idx
  have hrow := rowS_FP (F := F) hZ' hS' hG' hR' hD' hword
  exact flatMap_range_mem_FP' hD
    (FPPred.ite_mem_FP (FPPred.lt UnaryFn.idx (uval_unary hC'))
      (F.sumC_FP hZ' hR' (F.mul_FP hZ₂
        (blockOf_mem_FP (F.w_unary.comp hZ₂) (mem_FP_comp pairFst_mem_FP hrow) UnaryFn.idx)
        (tmE_FP hZ₂ hS₂ hG₂ hR₂ UnaryFn.idx)))
      (F.zero_FP' hZ'))

/-- The representation obtained from the canonical words is computed in polynomial time. -/
theorem outS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => outS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q)) ∈ FP :=
  Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP
        (Cobham.appendFn_mem_FP (ucode_FP (hD.add (UnaryFn.const 1)) (uval_unary hC))
          (wordsS_FP hcmp hZ hG hD hC)) (startS_FP hcmp hZ hS hG hR hD hC))
      (transS_FP hcmp hZ hS hG hR hD hC)) (termS_FP hcmp hZ hS hG hR hD hC)

/-- Computing the full canonical form is polynomial-time given a polynomial-time comparison. -/
theorem canonS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd) :
    (fun q => canonS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q)) ∈ FP :=
  outS_FP hcmp hZ hS hG hR hD (runS_FP hcmp hZ hS hG hR hD)

end CanonFP
end Counting
