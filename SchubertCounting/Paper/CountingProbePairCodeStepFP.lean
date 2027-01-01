module

public import SchubertCounting.Paper.CountingProbePairCodeStep
public import SchubertCounting.Paper.CountingProbePairCodeSolveFP

/-!
# One iteration on codes is computed in polynomial time

* `tblSubS_FP`, `tblStepYS_FP`, `tblStepXS_FP`: the blocks, the two list updates.
* `tblNormS_FP`: the normalization.
* `tblIterS_FP`: **one iteration of the proof of Theorem 6.12 is computed in polynomial time.**
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming FixedJoin

variable {F : FieldCode}
variable {Z X Y A Bits Bx By St SX SY : List Bool → List Bool}
variable {Q Nn Kk M Bb P I J Hh U Mx My Hx Hy : List Bool → ℕ}

/-- The block `(i, j)` of a coded window is computed in polynomial time. -/
theorem tblSubS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hQ : UnaryFn Q) (hN : UnaryFn Nn)
    (hK : UnaryFn Kk) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => tblSubS F (Z q) (X q) (Q q) (Nn q) (Kk q) (I q) (J q)) ∈ FP := by
  have hu := UnaryFn.idx.div hQ.lift
  exact tblEntriesS_FP (F := F) (e := fun q u c => tblAtS F (Z q) (X q) (Nn q) (Kk q)
      (I q * Q q + u / Kk q) (u % Kk q) (J q * Q q + c)) hZ (hQ.mul hK) hQ
    (tblAtS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX) hN.lift hK.lift
      ((hI.lift.mul hQ.lift).add (hu.div hK.lift)) (hu.mod hK.lift)
      ((hJ.lift.mul hQ.lift).add (UnaryFn.idx.mod hQ.lift)))

/-- The dimensions `tblDims` with unary parameters are unary. -/
theorem tblDims_unary {Nt G B Mm L N K : List Bool → ℕ} (hNt : UnaryFn Nt) (hG : UnaryFn G)
    (hB : UnaryFn B) (hM : UnaryFn Mm) (hL : UnaryFn L) (hN : UnaryFn N) (hK : UnaryFn K) :
    UpdDims.Unary fun q => tblDims (Nt q) (G q) (B q) (Mm q) (L q) (N q) (K q) :=
  ⟨hM, hL, hNt, hG, hB, hN, hK⟩

/-- The second-list update on codes is computed in polynomial time. -/
theorem tblStepYS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hB : Bits ∈ FP)
    (hM : UnaryFn M) (hH : UnaryFn Hh) (hb : UnaryFn Bb) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hK : UnaryFn Kk) :
    (fun q => tblStepYS F (Z q) (X q) (Y q) (Bits q) (M q) (Hh q) (Bb q) (P q) (Q q) (Kk q))
      ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hpq := hP.mul hQ
  have hOuts : (fun q => (List.range (P q * P q)).flatMap fun ij =>
      tblUpdateS F (Z q) (tblSubS F (Z q) (X q) (Q q) (P q * Q q) (Kk q) (ij / P q) (ij % P q))
        (Y q) (Bits q) (tblDims (Hh q) 1 (Bb q) (M q) (Q q) (Q q) (Kk q))) ∈ FP :=
    flatMap_range_mem_FP' (hP.mul hP)
      (tblUpdateS_FP hZ' (tblSubS_FP hZ' (mem_FP_comp pairFst_mem_FP hX) hQ.lift hpq.lift
          hK.lift (UnaryFn.idx.div hP.lift) (UnaryFn.idx.mod hP.lift))
        (mem_FP_comp pairFst_mem_FP hY) (mem_FP_comp pairFst_mem_FP hB)
        (tblDims_unary hH.lift (UnaryFn.const 1) hb.lift hM.lift hQ.lift hQ.lift hK.lift))
  have hK2 := (UnaryFn.const 2).mul hK
  have hu := UnaryFn.idx.div hpq.lift
  have hw := ((hQ.lift.mul hK2.lift).mul hQ.lift).mul (F.w_unary.comp hZ')
  exact tblEntriesS_FP (F := F) (e := fun q u c => tblAtS F (Z q)
      (blockOf (Q q * (2 * Kk q) * Q q * F.w (Z q)) ((List.range (P q * P q)).flatMap fun ij =>
        tblUpdateS F (Z q) (tblSubS F (Z q) (X q) (Q q) (P q * Q q) (Kk q) (ij / P q) (ij % P q))
          (Y q) (Bits q) (tblDims (Hh q) 1 (Bb q) (M q) (Q q) (Q q) (Kk q)))
        (u / (2 * Kk q) / Q q * P q + c / Q q)) (Q q) (2 * Kk q) (u / (2 * Kk q) % Q q)
        (u % (2 * Kk q)) (c % Q q))
    hZ (hpq.mul hK2) hpq
    (tblAtS_FP hZ' (blockOf_mem_FP hw (mem_FP_comp pairFst_mem_FP hOuts)
        ((((hu.div hK2.lift).div hQ.lift).mul hP.lift).add (UnaryFn.idx.mod hpq.lift |>.div
          hQ.lift)))
      hQ.lift hK2.lift ((hu.div hK2.lift).mod hQ.lift) (hu.mod hK2.lift)
      ((UnaryFn.idx.mod hpq.lift).mod hQ.lift))

/-- The first-list update on codes is computed in polynomial time. -/
theorem tblStepXS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hB : Bits ∈ FP)
    (hM : UnaryFn M) (hH : UnaryFn Hh) (hb : UnaryFn Bb) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hK : UnaryFn Kk) :
    (fun q => tblStepXS F (Z q) (X q) (Y q) (Bits q) (M q) (Hh q) (Bb q) (P q) (Q q) (Kk q))
      ∈ FP :=
  tblUpdateS_FP hZ hX hY hB (tblDims_unary hH hQ hb hM hP (hP.mul hQ) hK)

/-- The normalization on codes is computed in polynomial time. -/
theorem tblNormS_FP {C : List Bool → Bool} {K0 : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hA : A ∈ FP) (hN : UnaryFn Nn) (hK : UnaryFn Kk) (hK0 : UnaryFn K0) (hM : UnaryFn M)
    (hb : UnaryFn Bb) (hC : FPPred fun q => C q = true) :
    (fun q => tblNormS F (Z q) (X q) (A q) (Nn q) (Kk q) (K0 q) (M q) (Bb q) (C q)) ∈ FP := by
  have he := coeffWindowLeadS_unary F hZ
    (dropCoeffWindowS_FP F hZ hX hN hN hK hK0 (UnaryFn.const 0)) hN hN hK0
  have hU := UnaryFn.length hA
  have hShift : WordFn (fun q => (A q).length) fun q => 2 * (Bb q : ℤ) :=
    (WordFn.ofNat hU ((UnaryFn.const 2).mul hb)).of_eq fun q => by push_cast; rfl
  have hc : UnaryFn fun q => (C q).toNat :=
    (UnaryFn.ite hC (UnaryFn.const 1) (UnaryFn.const 0)).of_eq fun q => by
      cases C q <;> rfl
  have hOrder := wadd_mem_FP (wsub_mem_FP (wadd_mem_FP hA (WordFn.ofNat hU he)) hShift)
    (WordFn.ofNat hU hc)
  exact Cobham.appendFn_mem_FP hOrder (dropCoeffWindowS_FP F hZ hX hN hN hK hM he)

/-- **One iteration on codes is computed in polynomial time.** -/
theorem tblIterS_FP {C : List Bool → Bool} (hZ : Z ∈ FP) (hSX : SX ∈ FP) (hSY : SY ∈ FP)
    (hBx : Bx ∈ FP) (hBy : By ∈ FP) (hSt : St ∈ FP) (hMx : UnaryFn Mx) (hMy : UnaryFn My)
    (hHx : UnaryFn Hx) (hHy : UnaryFn Hy) (hb : UnaryFn Bb) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hU : UnaryFn U) (hC : FPPred fun q => C q = true) :
    (fun q => tblIterS F (Z q) (SX q) (SY q) (Bx q) (By q) (St q) (Mx q) (My q) (Hx q) (Hy q)
      (Bb q) (P q) (Q q) (U q) (C q)) ∈ FP := by
  have hpq := hP.mul hQ
  have h2 := UnaryFn.const 2
  have h6 := (UnaryFn.const 6).mul hb
  have h12 := h2.mul h6
  have h9 := (UnaryFn.const 9).mul hb
  have hd := take_mem_FP hSt hU
  have hW12 := doubleCoeffWindowS_FP F hZ (drop_mem_FP hSt hU) hpq hpq h6
  have hMid := tblNormS_FP (F := F) hZ (tblStepYS_FP (F := F) hZ hW12 hSY hBy hMy hHy hb hP hQ
    h12) (wadd_mem_FP hd hd) hpq (h2.mul h12) h12 h9 hb hC
  exact tblNormS_FP (F := F) hZ
    (tblStepXS_FP (F := F) hZ (drop_mem_FP hMid hU) hSX hBx hMx hHx hb hP hQ h9)
    (take_mem_FP hMid hU) hpq (h2.mul h9) h9 h6 hb hC

end Counting.ProbePair
