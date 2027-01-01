module

public import SchubertCounting.Paper.CountingProbePairCodeSolve
public import SchubertCounting.Paper.CountingProbePairCodeProbe

/-!
# The update of one list on codes is computed in polynomial time

Every entry of the coded system, right-hand side and readout of (8.27), (8.28) is a bounded
sum of products of entries read from the coded window and the coded probe tuple; the solve is
the polynomial-time column solver `FixedJoin.congruenceReadS`.

* `tblAtS_FP`, `tupAtS_FP`, `tblEntriesS_FP`: reading a window or a tuple, and writing a matrix
  entry by entry.
* `tblUpdateS_FP`: **the update of one list is computed in polynomial time.**
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming FixedJoin

variable {F : FieldCode}
variable {Z X Y Bits : List Bool → List Bool} {D : List Bool → UpdDims}
variable {Nn Kk M L A T C I U R R' V : List Bool → ℕ}

/-- Reading a coded window is polynomial-time. -/
theorem tblAtS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hN : UnaryFn Nn) (hK : UnaryFn Kk)
    (hA : UnaryFn A) (hT : UnaryFn T) (hC : UnaryFn C) :
    (fun q => tblAtS F (Z q) (X q) (Nn q) (Kk q) (A q) (T q) (C q)) ∈ FP :=
  FPPred.ite_mem_FP ((FPPred.lt hA hN).and ((FPPred.lt hT hK).and (FPPred.lt hC hN)))
    (F.ent_FP hZ hX hN ((hA.mul hK).add hT) hC) (F.zero_FP' hZ)

/-- Reading a coded tuple is polynomial-time. -/
theorem tupAtS_FP (hZ : Z ∈ FP) (hY : Y ∈ FP) (hM : UnaryFn M) (hL : UnaryFn L)
    (hI : UnaryFn I) (hA : UnaryFn A) (hC : UnaryFn C) :
    (fun q => tupAtS F (Z q) (Y q) (M q) (L q) (I q) (A q) (C q)) ∈ FP :=
  FPPred.ite_mem_FP ((FPPred.lt hI hM).and ((FPPred.lt hA hL).and (FPPred.lt hC hL)))
    (ryS_FP hZ hY hL hI hA hC) (F.zero_FP' hZ)

/-- A selected bit, as `0` or `1`, is a unary polynomial-time number. -/
theorem bitNat_unary (hB : Bits ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun q => (bitAt (Bits q) (I q)).toNat :=
  (UnaryFn.ite (FPPred.getBit hB hI) (UnaryFn.const 1) (UnaryFn.const 0)).of_eq fun q => by
    unfold bitAt
    cases (Bits q)[I q]?.getD false <;> rfl

private theorem tblProdS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hD : UpdDims.Unary D)
    (hL : UnaryFn L) (hA : UnaryFn A) (hC : UnaryFn C) (hT : UnaryFn T) :
    (fun q => tblProdS F (Z q) (X q) (D q) (L q) (A q) (C q) (T q)) ∈ FP := by
  have hng := hD.small.mul hD.passive
  have rd := fun {E : List Bool → ℕ} (hE : UnaryFn E) =>
    tblAtS_FP (F := F) hZ hX hD.side hD.precision hA hT hE
  exact FPPred.ite_mem_FP (FPPred.eq hL (UnaryFn.const 0))
    (F.addC_FP hZ (rd (((hD.letters.add (UnaryFn.const 1)).mul hng).add hC))
      (FPPred.ite_mem_FP (FPPred.lt hA hD.passive) (rd hC) (F.zero_FP' hZ)))
    (F.negC_FP hZ (rd ((hL.mul hng).add hC)))

private theorem tblLetterS_FP (hZ : Z ∈ FP) (hY : Y ∈ FP) (hD : UpdDims.Unary D)
    (hI : UnaryFn I) (hA : UnaryFn A) (hC : UnaryFn C) :
    (fun q => tblLetterS F (Z q) (Y q) (D q) (I q) (A q) (C q)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq hI (UnaryFn.const 0))
    (FPPred.ite_mem_FP (FPPred.eq hA hC) (F.one_FP' hZ) (F.zero_FP' hZ))
    (tupAtS_FP hZ hY hD.letters hD.large (hI.sub (UnaryFn.const 1)) hA hC)

private theorem tblSysCoeffS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hB : Bits ∈ FP)
    (hD : UpdDims.Unary D) (hU : UnaryFn U) (hR : UnaryFn R) (hR' : UnaryFn R') :
    (fun q => tblSysCoeffS F (Z q) (X q) (Y q) (Bits q) (D q) (U q) (R q) (R' q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hD' := hD.comp pairFst_mem_FP
  have hs := bitNat_unary (mem_FP_comp pairFst_mem_FP hB) UnaryFn.idx
  have hx := hD'.probeIdx hR.lift
  have hx' := hD'.probeIdx hR'.lift
  have ha := hD'.prodIdx hR.lift
  have hc := hD'.prodIdx hR'.lift
  refine F.sumC_FP hZ (hD.letters.add (UnaryFn.const 1)) ?_
  exact FPPred.ite_mem_FP (FPPred.le hs hU.lift)
    (F.mul_FP hZ' (tblLetterS_FP hZ' (mem_FP_comp pairFst_mem_FP hY) hD' UnaryFn.idx hx hx')
      (tblProdS_FP hZ' (mem_FP_comp pairFst_mem_FP hX) hD' UnaryFn.idx ha hc (hU.lift.sub hs)))
    (F.zero_FP' hZ')

/-- An entry of the coded flattened system is computed in polynomial time. -/
theorem tblSysS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hB : Bits ∈ FP)
    (hD : UpdDims.Unary D) (hU : UnaryFn U) (hV : UnaryFn V) :
    (fun q => tblSysS F (Z q) (X q) (Y q) (Bits q) (D q) (U q) (V q)) ∈ FP := by
  have hk := hD.precision
  exact FPPred.ite_mem_FP (FPPred.le (hV.mod hk) (hU.mod hk))
    (tblSysCoeffS_FP hZ hX hY hB hD ((hU.mod hk).sub (hV.mod hk)) (hU.div hk) (hV.div hk))
    (F.zero_FP' hZ)

/-- An entry of the coded flattened right-hand side is computed in polynomial time. -/
theorem tblRhsS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hD : UpdDims.Unary D) (hU : UnaryFn U)
    (hC : UnaryFn C) : (fun q => tblRhsS F (Z q) (X q) (D q) (U q) (C q)) ∈ FP := by
  have hk := hD.precision
  have hn := hD.side
  have hg := hD.passive
  have hR := hU.div hk
  exact FPPred.ite_mem_FP ((FPPred.le hD.budget (hU.mod hk)).and
      (FPPred.eq (hD.probeIdx hR) (hC.div hg)))
    (tblAtS_FP hZ hX hn hk (hD.prodIdx hR) ((hU.mod hk).sub hD.budget) (hC.mod hg))
    (F.zero_FP' hZ)

/-- An entry of the coded flattened readout is computed in polynomial time. -/
theorem tblReadS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hD : UpdDims.Unary D) (hO : UnaryFn A)
    (hT : UnaryFn T) (hV : UnaryFn V) :
    (fun q => tblReadS F (Z q) (X q) (D q) (A q) (T q) (V q)) ∈ FP := by
  have hk := hD.precision
  have hn := hD.side
  have hg := hD.passive
  have hR := hV.div hk
  have hu := hT.sub (hV.mod hk)
  exact FPPred.ite_mem_FP (FPPred.le (hV.mod hk) hT)
    (FPPred.ite_mem_FP ((FPPred.le hD.budget hu).and
        (FPPred.eq (hO.div hg) (hD.probeIdx hR)))
      (tblAtS_FP hZ hX hn hk (hO.mod hg) (hu.sub hD.budget) (hD.prodIdx hR)) (F.zero_FP' hZ))
    (F.zero_FP' hZ)

/-- **Writing a matrix entry by entry is polynomial-time.** The entry rule is evaluated at
`pair q (1^t)` with row `t / c` and column `t % c`. -/
theorem tblEntriesS_FP {e : List Bool → ℕ → ℕ → List Bool} (hZ : Z ∈ FP) (hR : UnaryFn R)
    (hC : UnaryFn C)
    (he : (fun y => e (pairFst y) ((pairSnd y).length / C (pairFst y))
      ((pairSnd y).length % C (pairFst y))) ∈ FP) :
    (fun q => tblEntriesS F (Z q) (R q) (C q) (e q)) ∈ FP :=
  flatMap_range_mem_FP' (hR.mul hC)
    (fitTo_mem_FP (F.w_unary.comp (mem_FP_comp pairFst_mem_FP hZ)) he)

/-- **The update of one list is computed in polynomial time.** -/
theorem tblUpdateS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hB : Bits ∈ FP)
    (hD : UpdDims.Unary D) :
    (fun q => tblUpdateS F (Z q) (X q) (Y q) (Bits q) (D q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have hD' := hD.comp pairFst_mem_FP
  have hrows := hD.rows
  have hrows' := hD'.rows
  have h2k := (UnaryFn.const 2).mul hD.precision
  have h2k' := (UnaryFn.const 2).mul hD'.precision
  have hnk := hD.side.mul h2k
  have hA := tblEntriesS_FP (F := F) (e := fun q => tblSysS F (Z q) (X q) (Y q) (Bits q) (D q)) hZ
    hrows hrows (tblSysS_FP hZ' hX' (mem_FP_comp pairFst_mem_FP hY)
      (mem_FP_comp pairFst_mem_FP hB) hD' (UnaryFn.idx.div hrows') (UnaryFn.idx.mod hrows'))
  have hRhs := tblEntriesS_FP (F := F) (e := fun q => tblRhsS F (Z q) (X q) (D q)) hZ hrows hD.side
    (tblRhsS_FP hZ' hX' hD' (UnaryFn.idx.div hD'.side) (UnaryFn.idx.mod hD'.side))
  have ho := UnaryFn.idx.div hrows'
  have hRd := tblEntriesS_FP (F := F) (e := fun q o v => tblReadS F (Z q) (X q) (D q)
      (o / (2 * (D q).precision)) (o % (2 * (D q).precision)) v) hZ hnk hrows
    (tblReadS_FP hZ' hX' hD' (ho.div h2k') (ho.mod h2k')
      (UnaryFn.idx.mod hrows'))
  exact congruenceReadS_FP hZ hA hRhs hRd hrows hrows hnk hD.side

end Counting.ProbePair
