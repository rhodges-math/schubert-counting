module

public import SchubertCounting.Paper.CountingVectorBlocksRun
public import SchubertCounting.Paper.CountingProbePairRunFP

/-!
# The procedure of Corollary 6.13 runs in polynomial time

Every part of the procedure of Corollary 6.13 is computed in polynomial time in the total bit
length of the input: the matrix size `h = h_0`, the exponents `a_i = enc(ν(q_i))` (`k` is in
unary), the answers of Theorem 6.12, and the decoding of every block.

* `vectorBlocksRaw_FP`: **the procedure runs in polynomial time**.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity LinearProgramming AnchorBasis Finset VectorValuation ScalarBlocks FixedJoin

noncomputable section

variable {W K : List Bool → ℕ}

/-- The shift `Σ_{j<k} T β^{k-1-j}` is computed in polynomial time. -/
theorem vbShift_wordFn {β T : List Bool → ℤ} (hβ : WordFn W β) (hT : WordFn W T)
    (hK : UnaryFn K) : WordFn W fun q => vbShift (β q) (T q) (K q) := by
  have hP := (hβ.comp pairFst_mem_FP).pow ((hK.lift.sub (UnaryFn.const 1)).sub UnaryFn.index)
  unfold vbShift
  exact WordFn.sum hβ.width hK ((hT.comp pairFst_mem_FP).mul hP)

/-- The word digit `⌊r / P⌋ mod B` is computed in polynomial time. -/
theorem digW_wordFn {b x p : List Bool → ℤ} (hb : WordFn W b) (hx : WordFn W x)
    (hp : WordFn W p) : WordFn W fun q => VecVer.digW (W q) (b q) (x q) (p q) := by
  have h1 := Ellipsoid.WordFn.fdivW hx hp
  exact h1.sub (hb.mul (Ellipsoid.WordFn.fdivW h1 hb))

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)
  {Z A V : List Bool → List Bool} {S : List Bool → ℕ}
  (hZ : Z ∈ FP) (hA : A ∈ FP) (hV : V ∈ FP) (hS : UnaryFn S) (hK : UnaryFn K)

include hZ

/-- The matrix size `h = h_0` is a unary function. -/
theorem vbH_unary : UnaryFn fun q => vbH B hG hR hN (Z q) :=
  (ProbePair.probePairH0_unary B hG hR hN).comp hZ

include hG hR hK in
/-- The number of coordinates is a unary function. -/
theorem vbCount_unary : UnaryFn fun q => vbCount (G := G) (R := R) (Z q) (K q) :=
  ((hG.comp hZ).add (hR.comp hZ)).mul hK

include hS in
/-- The degree bound is a unary function. -/
theorem vbDeg_unary : UnaryFn fun q => vbDeg B hG hR hN (Z q) (S q) :=
  (hS.mul (vbH_unary B hG hR hN hZ)).mul (vbH_unary B hG hR hN hZ)

include hV hS hK

/-- The word width of the exponents is a unary function. -/
theorem vbW_unary : UnaryFn fun q => vbW B hG hR hN (Z q) (V q) (S q) (K q) :=
  vbWidth_unary hV (vbCount_unary hG hR hZ hK) hK (vbDeg_unary B hG hR hN hZ hS)

omit hZ hV hS hK in
/-- The code width is at most the word width of the exponents. -/
theorem codeWidth_le_vbW (z V : List Bool) (t k : ℕ) :
    codeWidth V ≤ vbW B hG hR hN z V t k :=
  (codeWidth_le_vbDigitW V _).trans (vbDigitW_le_vbWidth V _ _ _)

/-- **The exponents `a_i` are computed in polynomial time.** -/
theorem vbA_wordFn {I : List Bool → ℕ} (hI : UnaryFn I) :
    WordFn (fun q => vbW B hG hR hN (Z q) (V q) (S q) (K q))
      fun q => vbA B hG hR hN (Z q) (V q) (S q) (K q) (I q) :=
  vbExp_wordFn (vbW_unary B hG hR hN hZ hV hS hK) hV (vbCount_unary hG hR hZ hK)
    (fun _ => codeWidth_le_vbW B hG hR hN _ _ _ _) hK (vbDeg_unary B hG hR hN hZ hS) hI

/-- The exponents of the first list are written in polynomial time. -/
theorem vbCX_FP : (fun q => vbCX B hG hR hN (Z q) (V q) (S q) (K q)) ∈ FP :=
  flatMap_range_mem_FP' (hG.comp hZ) (vbA_wordFn B hG hR hN (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hV) hS.lift hK.lift UnaryFn.index).mem_FP

/-- The exponents of the second list are written in polynomial time. -/
theorem vbCY_FP : (fun q => vbCY B hG hR hN (Z q) (V q) (S q) (K q)) ∈ FP :=
  flatMap_range_mem_FP' (hR.comp hZ) (vbA_wordFn B hG hR hN (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hV) hS.lift hK.lift
    ((hG.comp (mem_FP_comp pairFst_mem_FP hZ)).add UnaryFn.index)).mem_FP

include hA in
/-- **The answers of Theorem 6.12 are computed in polynomial time.** -/
theorem vbOrders_FP : (fun q => vbOrders B hG hR hN (Z q) (A q) (V q) (S q) (K q)) ∈ FP :=
  ProbePair.probePairBlocksZ_FP B hG hR hN hZ hA (vbCX_FP B hG hR hN hZ hV hS hK)
    (vbCY_FP B hG hR hN hZ hV hS hK) hS (vbW_unary B hG hR hN hZ hV hS hK)

/-- The word width of the returned orders is a unary function. -/
theorem vbOrderW_unary : UnaryFn fun q => vbOrderW B hG hR hN (Z q) (V q) (S q) (K q) :=
  ProbePair.probePairWidthZ_unary B hG hN hZ (vbW_unary B hG hR hN hZ hV hS hK)

/-- The output width is a unary function. -/
theorem vbOutW_unary : UnaryFn fun q => vbOutW B hG hR hN (Z q) (V q) (S q) (K q) :=
  (vbOrderW_unary B hG hR hN hZ hV hS hK).add (vbW_unary B hG hR hN hZ hV hS hK)

variable {Rr Cc : List Bool → ℕ} (hRr : UnaryFn Rr) (hCc : UnaryFn Cc)
include hA hRr hCc

/-- The returned answer of a block is read in polynomial time. -/
theorem vbAnswer_FP :
    (fun q => vbAnswer B hG hR hN (Z q) (A q) (V q) (S q) (K q) (Rr q) (Cc q)) ∈ FP := by
  have hU := vbOrderW_unary B hG hR hN hZ hV hS hK
  have hcol := blockOf_mem_FP ((UnaryFn.const 1).add (hS.mul (hU.add (UnaryFn.const 2))))
    (drop_mem_FP (vbOrders_FP B hG hR hN hZ hA hV hS hK) (UnaryFn.const 1)) hCc
  exact blockOf_mem_FP (hU.add (UnaryFn.const 2)) (drop_mem_FP hcol (UnaryFn.const 1)) hRr

/-- The returned order of a block is a word at the output width. -/
theorem vbOrderAt_wordFn : WordFn (fun q => vbOutW B hG hR hN (Z q) (V q) (S q) (K q))
    fun q => vbOrderAt B hG hR hN (Z q) (A q) (V q) (S q) (K q) (Rr q) (Cc q) :=
  Ellipsoid.WordFn.wordInt (vbOutW_unary B hG hR hN hZ hV hS hK)
    (drop_mem_FP (vbAnswer_FP B hG hR hN hZ hA hV hS hK hRr hCc) (UnaryFn.const 2)) fun q => by
      have h := length_blockOf (vbOrderW B hG hR hN (Z q) (V q) (S q) (K q) + 2)
        ((blockColumnAnswers (vbOrderW B hG hR hN (Z q) (V q) (S q) (K q)) (S q)
          (vbOrders B hG hR hN (Z q) (A q) (V q) (S q) (K q)) (Cc q)).drop 1) (Rr q)
      rw [List.length_drop]
      unfold vbAnswer blockAnswer vbOutW
      omega

/-- The finiteness flag of a block is read in polynomial time. -/
theorem vbFinite_FP :
    (fun q => [vbFinite B hG hR hN (Z q) (A q) (V q) (S q) (K q) (Rr q) (Cc q)]) ∈ FP :=
  getBit_mem_FP (vbAnswer_FP B hG hR hN hZ hA hV hS hK hRr hCc) (UnaryFn.const 1)

omit hA hRr hCc

/-- The bound `R` is a word at the output width. -/
theorem vbR_wordFn : WordFn (fun q => vbOutW B hG hR hN (Z q) (V q) (S q) (K q))
    fun q => vbR B hG hR hN (Z q) (V q) (S q) (K q) := by
  have hW := vbOutW_unary B hG hR hN hZ hV hS hK
  have h := ((WordFn.const hW 2).mul (WordFn.ofNat hW (vbDeg_unary B hG hR hN hZ hS))).mul_pow
    (vbDigitW_unary hV (vbCount_unary hG hR hZ hK))
  exact h.of_eq fun q => by simp only [vbR, vbBound]

/-- The radix `β` is a word at the output width. -/
theorem vbBeta_wordFn : WordFn (fun q => vbOutW B hG hR hN (Z q) (V q) (S q) (K q))
    fun q => vbBeta B hG hR hN (Z q) (V q) (S q) (K q) :=
  vbRadix_wordFn (vbOutW_unary B hG hR hN hZ hV hS hK) hV (vbCount_unary hG hR hZ hK)
    (vbDeg_unary B hG hR hN hZ hS)

variable {L : List Bool → ℕ} (hL : UnaryFn L)
include hA hRr hCc hL

/-- **The decoded integers of a block are computed in polynomial time.** -/
theorem vbEntry_wordFn : WordFn (fun q => vbOutW B hG hR hN (Z q) (V q) (S q) (K q))
    fun q => vbEntry B hG hR hN (Z q) (A q) (V q) (S q) (K q) (Rr q) (Cc q) (L q) := by
  have hW := vbOutW_unary B hG hR hN hZ hV hS hK
  have hβ := vbBeta_wordFn B hG hR hN hZ hV hS hK
  have hT := vbR_wordFn B hG hR hN hZ hV hS hK
  have hD := vbDen_wordFn hW hV (vbCount_unary hG hR hZ hK) fun q =>
    (codeWidth_le_vbW B hG hR hN _ _ _ _).trans (Nat.le_add_left _ _)
  have hx := (vbOrderAt_wordFn B hG hR hN hZ hA hV hS hK hRr hCc).add
    (vbShift_wordFn hβ hT hK)
  have hd := (digW_wordFn hβ hx (hβ.pow ((hK.sub (UnaryFn.const 1)).sub
    (hL.sub (UnaryFn.const 1))))).sub hT
  exact WordFn.ite (FPPred.eq hL (UnaryFn.const 0)) hD hd

omit hRr hCc hL

/-- The stored value of a block is written in polynomial time. -/
theorem vbBlockCode_FP {Q : List Bool → ℕ} (hQ : UnaryFn Q) :
    (fun q => vbBlockCode B hG hR hN (Z q) (A q) (V q) (S q) (K q) (Q q)) ∈ FP := by
  have hZ' : (fun q => Z (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hA' : (fun q => A (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP hA
  have hV' : (fun q => V (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP hV
  have hflag := vbFinite_FP B hG hR hN hZ hA hV hS hK (hQ.div hS) (hQ.mod hS)
  have hvec := vecStr_mem_FP (W := fun q => vbOutW B hG hR hN (Z q) (V q) (S q) (K q))
    (f := fun q l => vbEntry B hG hR hN (Z q) (A q) (V q) (S q) (K q) (Q q / S q) (Q q % S q) l)
    (hK.add (UnaryFn.const 1))
    (vbEntry_wordFn B hG hR hN hZ' hA' hV' hS.lift hK.lift (hQ.lift.div hS.lift)
      (hQ.lift.mod hS.lift) UnaryFn.index)
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP hflag hvec) fun q => rfl

omit hZ in
/-- **Corollary 6.13: the procedure runs in polynomial time** in the total bit length of the
input: the data of Theorem 6.12, the code of the pencil, the unary `k` and the binary code of
`ν(q_1), …, ν(q_m)`. -/
theorem vectorBlocksRaw_FP :
    (fun z => vectorBlocksRaw B hG hR hN z (A z) (V z) (S z) (K z)) ∈ FP := by
  have h1 : (fun q : List Bool => pairFst q) ∈ FP := pairFst_mem_FP
  have hb := getBit_mem_FP (vbOrders_FP B hG hR hN id_mem_FP hA hV hS hK) (UnaryFn.const 0)
  have hW := vbOutW_unary B hG hR hN id_mem_FP hV hS hK
  have hA' : (fun q => A (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP hA
  have hV' : (fun q => V (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP hV
  have hblocks := flatMap_range_mem_FP'
    (e := fun z q => vbBlockCode B hG hR hN z (A z) (V z) (S z) (K z) q) (hS.mul hS)
    (vbBlockCode_FP B hG hR hN h1 hA' hV' hS.lift hK.lift UnaryFn.index)
  have h := Cobham.appendFn_mem_FP hb (Cobham.appendFn_mem_FP (hW.replicate_mem_FP true)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hblocks))
  exact mem_FP_of_eq h fun z => rfl

end

end Counting.VectorBlocks
