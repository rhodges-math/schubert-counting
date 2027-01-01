module

public import SchubertCounting.Paper.CountingFixedJoinDetPrefixCode
public import SchubertCounting.Paper.CountingFixedJoinScalarOrderCode
public import SchubertCounting.Ellipsoid.WordSem

/-! # The packed signed determinant algorithm -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- A common signed width for the sum of at most \(s\) scalar orders. The scalar
input words have one sign bit beyond the typed cost width. -/
def productDetWordWidth (d : ProductJoinCodeShape) (s width : ℕ) : ℕ :=
  scalarProductWordWidth d s (width + 1) + s + 1

/-- A determinant state has one success flag, one signed word, and two prefix tables. -/
def productDetStateWidth (d : ProductJoinCodeShape) (s width : ℕ) : ℕ :=
  1 + productDetWordWidth d s width + s * s + s * s

/-- Put the validity flag, signed accumulator, and two tables in the state packet. -/
def packProductDetState (order rows cols : List Bool) : List Bool :=
  [true] ++ order ++ rows ++ cols

/-- Extend once and subtract the signed order of the new diagonal inverse entry. -/
def productDetStepS (z C X Y CX CY : List Bool) (d : ProductJoinCodeShape)
    (s width j : ℕ) (state : List Bool) : List Bool :=
  if state[0]?.getD false then
    let U := productDetWordWidth d s width
    let rows := (state.drop (1 + U)).take (s * s)
    let cols := (state.drop (1 + U + s * s)).take (s * s)
    let p := productPrefixSelectS F z C X Y rows cols d s j
    if p < s * s then
      let a := p / s
      let b := p % s
      let B := productPrefixMinorS F z C rows cols d s j a b
      let v := productPrefixPivotS F z j
      let row := productRowOrderS F z B X Y v v CX CY d (j + 1) (width + 1)
      if row[0]?.getD false && row[1]?.getD false then
        let V := scalarProductWordWidth d (j + 1) (width + 1)
        let delta := word U (wordInt ((row.drop 2).take (min V U)))
        packProductDetState (fitTo U (wsub ((state.drop 1).take U) delta))
          (productPrefixStoreS s j rows a) (productPrefixStoreS s j cols b)
      else [false]
    else [false]
  else [false]

/-- The fixed-width determinant state after all prefix extensions. -/
def productDetStateS (z C X Y CX CY : List Bool) (d : ProductJoinCodeShape)
    (s width : ℕ) : List Bool :=
  let U := productDetWordWidth d s width
  let cap := productDetStateWidth d s width
  let empty := List.replicate (s * s) false
  loopN (fun j state => fitTo cap (productDetStepS F z C X Y CX CY d s width j state))
    s (packProductDetState (word U 0) empty empty)

/-- Test the full square, then return success and finiteness flags and the signed order. -/
def productDetOrderS (z C X Y CX CY : List Bool) (d : ProductJoinCodeShape)
    (s width : ℕ) : List Bool :=
  let U := productDetWordWidth d s width
  if productZeroBaseFullS F z C X Y d s then
    let state := productDetStateS F z C X Y CX CY d s width
    if state[0]?.getD false then [true, true] ++ (state.drop 1).take U
    else [false, false] ++ word U 0
  else [true, false] ++ word U 0

section Complexity

variable {Z C X Y CX CY State : List Bool → List Bool} {D : List Bool → ProductJoinCodeShape}
  {S W J : List Bool → ℕ}

/-- The word width of the determinant order is polynomial-time in unary. -/
theorem productDetWordWidth_unary (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hw : UnaryFn W) :
    UnaryFn fun q => productDetWordWidth (D q) (S q) (W q) :=
  ((scalarProductWordWidth_unary hd hs (hw.add (UnaryFn.const 1))).add hs).add (UnaryFn.const 1)

/-- The state width of the determinant order is polynomial-time in unary. -/
theorem productDetStateWidth_unary (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hw : UnaryFn W) :
    UnaryFn fun q => productDetStateWidth (D q) (S q) (W q) :=
  (((UnaryFn.const 1).add (productDetWordWidth_unary hd hs hw)).add (hs.mul hs)).add (hs.mul hs)

private theorem productDetStepS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hState : State ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) (hw : UnaryFn W) (hj : UnaryFn J) :
    (fun q => productDetStepS F (Z q) (C q) (X q) (Y q) (CX q) (CY q)
      (D q) (S q) (W q) (J q) (State q)) ∈ FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have h2 := UnaryFn.const 2
  have hU := productDetWordWidth_unary hd hs hw
  have hCap := hs.mul hs
  have hRows := take_mem_FP (drop_mem_FP hState (h1.add hU)) hCap
  have hCols := take_mem_FP (drop_mem_FP hState ((h1.add hU).add hCap)) hCap
  have hp := productPrefixSelectS_unary F hz hC hx hy hRows hCols hd hs hj
  have ha := hp.div hs
  have hb := hp.mod hs
  have hB := productPrefixMinorS_FP F hz hC hRows hCols hd hs hj ha hb
  have hv := productPrefixPivotS_FP F hz hj
  have hNext := hj.add h1
  have hRaw := hw.add h1
  have hRow := productRowOrderS_FP F hz hB hx hy hv hv hCX hCY hd hNext hRaw
  have hV := scalarProductWordWidth_unary hd hNext hRaw
  have hPayload := take_mem_FP (drop_mem_FP hRow h2) (hV.min hU)
  have hDelta := Ellipsoid.WordFn.wordInt hU hPayload (fun q => by
    simp only [List.length_take]
    exact (min_le_left _ _).trans (min_le_right _ _))
  have hOrder := fitTo_mem_FP hU (wsub_mem_FP (take_mem_FP (drop_mem_FP hState h1) hU) hDelta)
  have hNewRows := productPrefixStoreS_FP hs hj hRows ha
  have hNewCols := productPrefixStoreS_FP hs hj hCols hb
  have hGood := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hOrder)
        hNewRows) hNewCols
  have hBad := constFn_mem_FP [false]
  exact FPPred.ite_mem_FP (FPPred.of_flag (getBit_mem_FP hState h0))
    (FPPred.ite_mem_FP (FPPred.lt hp hCap)
      (FPPred.ite_mem_FP (((FPPred.of_flag (getBit_mem_FP hRow h0)).and
        (FPPred.of_flag (getBit_mem_FP hRow h1))).of_iff (fun _ => by simp only [Bool.and_eq_true]))
        hGood hBad) hBad) hBad

/-- The determinant order state takes polynomial time. -/
theorem productDetStateS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hw : UnaryFn W) :
    (fun q => productDetStateS F (Z q) (C q) (X q) (Y q) (CX q) (CY q) (D q) (S q) (W q)) ∈ FP := by
  have hU := productDetWordWidth_unary hd hs hw
  have hCap := productDetStateWidth_unary hd hs hw
  have hEmpty := (hs.mul hs).replicate_mem_FP false
  have hInit := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
        (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (WordFn.zero hU)) hEmpty) hEmpty
  have hStep := productDetStepS_FP F (mem_FP_comp ctx₂_mem_FP hz) (mem_FP_comp ctx₂_mem_FP hC)
    (mem_FP_comp ctx₂_mem_FP hx) (mem_FP_comp ctx₂_mem_FP hy) (mem_FP_comp ctx₂_mem_FP hCX)
    (mem_FP_comp ctx₂_mem_FP hCY) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (hd.comp ctx₂_mem_FP) (hs.comp ctx₂_mem_FP) (hw.comp ctx₂_mem_FP) UnaryFn.idx
  exact loopN_mem_FP (fitTo_mem_FP (hCap.comp ctx₂_mem_FP) hStep) hInit hs hCap
        (fun _ _ _ _ => length_fitTo _ _) (fun q => by
      simp [packProductDetState, productDetStateWidth]
      omega)

/-- The serialized signed determinant algorithm takes polynomial bit time. -/
theorem productDetOrderS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hw : UnaryFn W) :
    (fun q => productDetOrderS F (Z q) (C q) (X q) (Y q) (CX q) (CY q) (D q) (S q) (W q)) ∈ FP := by
  have hU := productDetWordWidth_unary hd hs hw
  have hState := productDetStateS_FP F hz hC hx hy hCX hCY hd hs hw
  have hOK := FPPred.of_flag (getBit_mem_FP hState (UnaryFn.const 0))
  have hFinite := Cobham.appendFn_mem_FP (constFn_mem_FP [true, true])
    (take_mem_FP (drop_mem_FP hState (UnaryFn.const 1)) hU)
  have hFail := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) (WordFn.zero hU)
  have hTop := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (WordFn.zero hU)
  exact FPPred.ite_mem_FP (productZeroBaseFullS_pred F hz hC hx hy hd hs)
    (FPPred.ite_mem_FP hOK hFinite hFail) hTop

end Complexity

end Counting.FixedJoin
