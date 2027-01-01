module

public import SchubertCounting.Paper.CountingProbePairCodeInit
public import SchubertCounting.Paper.CountingProbePairCodeSolveFP

/-!
# The start of the run on codes is computed in polynomial time

* `initMatS_FP`, `initInvS_FP`, `initInvertS_pred`: `A_0(S_X, S_Y)`, its computed inverse and
  the invertibility test.
* `initWindowS_FP`, `blockZeroS_pred`: the initial windows and the zero test of the blocks.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming FixedJoin

variable {F : FieldCode}
variable {Z A X SX SY : List Bool → List Bool}
variable {Mf Mg T P Q Kk U V Rr Cc Nn : List Bool → ℕ}

/-- A matrix written entry by entry has `r c` blocks of the field width. -/
theorem length_tblEntriesS (z : List Bool) (r c : ℕ) (e : ℕ → ℕ → List Bool) :
    (tblEntriesS F z r c e).length = r * c * F.w z := by
  unfold tblEntriesS
  rw [length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _]

private theorem selOne_FP {Pr : List Bool → Prop} [DecidablePred Pr] (hZ : Z ∈ FP)
    (hP : FPPred Pr) : (fun q => if Pr q then F.one (Z q) else F.zero (Z q)) ∈ FP :=
  FPPred.ite_mem_FP hP (F.one_FP' hZ) (F.zero_FP' hZ)

/-- An entry of the code of `A_0(S_X, S_Y)` is computed in polynomial time. -/
theorem initEntryS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hSX : SX ∈ FP) (hSY : SY ∈ FP)
    (hMf : UnaryFn Mf) (hMg : UnaryFn Mg) (hT : UnaryFn T) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hU : UnaryFn U) (hV : UnaryFn V) :
    (fun q => initEntryS F (Z q) (A q) (SX q) (SY q) (Mf q) (Mg q) (T q) (P q) (Q q) (U q)
      (V q)) ∈ FP := by
  have hr := (hU.div hQ).div hP
  have hx := (hU.div hQ).mod hP
  have hy := hU.mod hQ
  have hr' := (hV.div hQ).div hP
  have hx' := (hV.div hQ).mod hP
  have hy' := hV.mod hQ
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hA' := mem_FP_comp pairFst_mem_FP hA
  have h0 := F.mul_FP hZ (affineCoefficientS_FP F hZ hA hT (UnaryFn.const 0) hr hr')
    (selOne_FP (F := F) hZ ((FPPred.eq hx hx').and (FPPred.eq hy hy')))
  have h1 := F.sumC_FP (g := fun q i => F.mul (Z q) (F.mul (Z q)
      (affineCoefficientS F (Z q) (A q) (T q) (i + 1) (U q / Q q / P q) (V q / Q q / P q))
      (FPNormRank.ryS F (Z q) (SX q) (P q) i (U q / Q q % P q) (V q / Q q % P q)))
      (if U q % Q q = V q % Q q then F.one (Z q) else F.zero (Z q))) hZ hMf
      (F.mul_FP hZ' (F.mul_FP hZ'
      (affineCoefficientS_FP F hZ' hA' hT.lift (UnaryFn.idx.add (UnaryFn.const 1)) hr.lift
        hr'.lift)
      (ryS_FP hZ' (mem_FP_comp pairFst_mem_FP hSX) hP.lift UnaryFn.idx hx.lift hx'.lift))
    (selOne_FP (F := F) hZ' (FPPred.eq hy.lift hy'.lift)))
  have h2 := F.sumC_FP (g := fun q j => F.mul (Z q) (F.mul (Z q)
      (affineCoefficientS F (Z q) (A q) (T q) (Mf q + 1 + j) (U q / Q q / P q)
        (V q / Q q / P q))
      (if U q / Q q % P q = V q / Q q % P q then F.one (Z q) else F.zero (Z q)))
      (FPNormRank.ryS F (Z q) (SY q) (Q q) j (U q % Q q) (V q % Q
          q))) hZ hMg (F.mul_FP hZ' (F.mul_FP hZ'
      (affineCoefficientS_FP F hZ' hA' hT.lift ((hMf.lift.add (UnaryFn.const 1)).add UnaryFn.idx)
        hr.lift hr'.lift)
      (selOne_FP (F := F) hZ' (FPPred.eq hx.lift hx'.lift)))
    (ryS_FP hZ' (mem_FP_comp pairFst_mem_FP hSY) hQ.lift UnaryFn.idx hy.lift hy'.lift))
  exact F.addC_FP hZ (F.addC_FP hZ h0 h1) h2

/-- The code of `A_0(S_X, S_Y)` is computed in polynomial time. -/
theorem initMatS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hSX : SX ∈ FP) (hSY : SY ∈ FP)
    (hMf : UnaryFn Mf) (hMg : UnaryFn Mg) (hT : UnaryFn T) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun q => initMatS F (Z q) (A q) (SX q) (SY q) (Mf q) (Mg q) (T q) (P q) (Q q)) ∈ FP := by
  have hn := (hT.mul hP).mul hQ
  have hn' := hn.comp pairFst_mem_FP
  exact tblEntriesS_FP (F := F) (e := fun q => initEntryS F (Z q) (A q) (SX q) (SY q) (Mf q)
      (Mg q) (T q) (P q) (Q q)) hZ hn hn
    (initEntryS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hA)
      (mem_FP_comp pairFst_mem_FP hSX) (mem_FP_comp pairFst_mem_FP hSY) hMf.lift hMg.lift
      hT.lift hP.lift hQ.lift (UnaryFn.idx.div hn') (UnaryFn.idx.mod hn'))

/-- The code of the identity matrix is computed in polynomial time. -/
theorem idMatS_FP (hZ : Z ∈ FP) (hN : UnaryFn Nn) :
    (fun q => idMatS F (Z q) (Nn q)) ∈ FP := by
  have hN' := hN.comp pairFst_mem_FP
  exact tblEntriesS_FP (F := F) (e := fun q a b => if a = b then F.one (Z q) else F.zero (Z q))
    hZ hN hN (selOne_FP (F := F) (mem_FP_comp pairFst_mem_FP hZ)
      (FPPred.eq (UnaryFn.idx.div hN') (UnaryFn.idx.mod hN')))

/-- The computed inverse is computed in polynomial time. -/
theorem initInvS_FP {M : List Bool → List Bool} (hZ : Z ∈ FP) (hM : M ∈ FP) (hN : UnaryFn Nn) :
    (fun q => initInvS F (Z q) (M q) (Nn q)) ∈ FP :=
  congruenceReadS_FP hZ hM (idMatS_FP (F := F) hZ hN) (idMatS_FP (F := F) hZ hN) hN hN hN hN

/-- The invertibility test of `A_0(S_X, S_Y)` is decided in polynomial time. -/
theorem initInvertS_pred (hZ : Z ∈ FP) (hA : A ∈ FP) (hSX : SX ∈ FP) (hSY : SY ∈ FP)
    (hMf : UnaryFn Mf) (hMg : UnaryFn Mg) (hT : UnaryFn T) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    FPPred fun q => initInvertS F (Z q) (initMatS F (Z q) (A q) (SX q) (SY q) (Mf q) (Mg q)
      (T q) (P q) (Q q)) (T q * P q * Q q) = true := by
  have hn := (hT.mul hP).mul hQ
  have hr := F.rankS_unary hZ (initMatS_FP (F := F) hZ hA hSX hSY hMf hMg hT hP hQ) hn hn
    fun q => by
      unfold initMatS
      rw [length_tblEntriesS]
  exact (FPPred.eq hr hn).of_iff fun q => by simp [initInvertS]

/-- The initial windows are computed in polynomial time. -/
theorem initWindowS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hT : UnaryFn T) (hP : UnaryFn P)
    (hQ : UnaryFn Q) (hK : UnaryFn Kk) (hR : UnaryFn Rr) (hC : UnaryFn Cc) :
    (fun q => initWindowS F (Z q) (X q) (T q) (P q) (Q q) (Kk q) (Rr q) (Cc q)) ∈ FP := by
  have hpq := hP.mul hQ
  have hpq' := hpq.comp pairFst_mem_FP
  have hu := UnaryFn.idx.div hpq'
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  exact tblEntriesS_FP (F := F) (e := fun q u c' => if u % Kk q = 0 then
      F.ent (Z q) (X q) (T q * P q * Q q) (Rr q * (P q * Q q) + u / Kk q)
        (Cc q * (P q * Q q) + c') else F.zero (Z q)) hZ (hpq.mul hK) hpq
    (FPPred.ite_mem_FP (FPPred.eq (hu.mod hK.lift) (UnaryFn.const 0))
      (F.ent_FP hZ' (mem_FP_comp pairFst_mem_FP hX) ((hT.lift.mul hP.lift).mul hQ.lift)
        ((hR.lift.mul hpq').add (hu.div hK.lift))
        ((hC.lift.mul hpq').add (UnaryFn.idx.mod hpq'))) (F.zero_FP' hZ'))

/-- The zero test of a block is decided in polynomial time. -/
theorem blockZeroS_pred (hZ : Z ∈ FP) (hX : X ∈ FP) (hT : UnaryFn T) (hP : UnaryFn P)
    (hQ : UnaryFn Q) (hR : UnaryFn Rr) (hC : UnaryFn Cc) :
    FPPred fun q => blockZeroS F (Z q) (X q) (T q) (P q) (Q q) (Rr q) (Cc q) = true := by
  have hpq := hP.mul hQ
  have he := coeffWindowLeadS_unary F hZ
    (initWindowS_FP (F := F) hZ hX hT hP hQ (UnaryFn.const 1) hR hC) hpq hpq (UnaryFn.const 1)
  exact (FPPred.eq he (UnaryFn.const 1)).of_iff fun q => by simp [blockZeroS]

end Counting.ProbePair
