
module

public import SchubertCounting.Paper.CountingFixedJoinZeroPencilCode
public import SchubertCounting.Paper.CountingFixedJoinDigitLoopCode

/-! # Serialized evaluation of signed scalar inverse-output orders -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- The window at the coded pair of points `x` and `y`: the constant coefficients of the
initial output in degree zero, and zero coefficients in every other degree. -/
def productZeroPointS (z C X Y u v : List Bool) (d : ProductJoinCodeShape) (s N x y : ℕ) :
    List Bool :=
  let n := joinPointSizeS d.secondSize y
  let m := joinPointSizeS d.firstSize x
  let O := productZeroOutputS F z C X Y u v d s x y
  writeProductPointS F z d x y N fun i a t j c =>
    if t = 0 then F.ent z O (m * n) (i * n + a) (j * n + c) else F.zero z

/-- The constant coefficients of the initial output, followed by zero coefficients. -/
def productZeroTablesS (z C X Y u v : List Bool) (d : ProductJoinCodeShape) (s N : ℕ) : List Bool :=
  writeProductPointsS F z d N fun x y => productZeroPointS F z C X Y u v d s N x y

/-- Width of the signed accumulator. -/
def scalarProductWordWidth (d : ProductJoinCodeShape) (s W : ℕ) : ℕ := W + 2 * d.firstSize * s + 5


/-- Evaluate one row after the shared affine square has passed its fullness test. -/
def fullProductRowOrderS (z C X Y u v costX costY : List Bool)
    (d : ProductJoinCodeShape) (s W : ℕ) : List Bool :=
  let U := scalarProductWordWidth d s W
  let b := 2 * d.firstSize * s
  let border := productBorderCodeS F z C u v d s
  if productZeroBaseFullS F z border X Y d (s + 1) then
    let initial := productZeroTablesS F z C X Y u v d s (6 * b)
    let state := productSignedOrderRunS F z X Y costX costY initial d b U W
    if state[0]?.getD false then [true, true] ++ fitTo U ((state.drop 1).take U)
    else [false, false] ++ word U 0
  else [true, false] ++ word U 0

/-- Test the common square, then compute the requested row's order. The leading bits indicate
success and finiteness. A singular square produces the unsuccessful code. -/
def productRowOrderS (z C X Y u v costX costY : List Bool)
    (d : ProductJoinCodeShape) (s W : ℕ) : List Bool :=
  if productZeroBaseFullS F z C X Y d s then fullProductRowOrderS F z C X Y u v costX costY d s W
  else [false, false] ++ word (scalarProductWordWidth d s W) 0


/-- Compute orders for a packed list of rows, sharing the common square's fullness test. -/
def productRowOrdersS (z C X Y rows v costX costY : List Bool)
    (d : ProductJoinCodeShape) (s W count : ℕ) : List Bool :=
  if productZeroBaseFullS F z C X Y d s then
    [true] ++ (List.range count).flatMap fun i =>
      fullProductRowOrderS F z C X Y (blockOf (s * F.w z) rows i) v costX costY d s W
  else [false]

section Complexity

variable {Z C X Y U V CX CY : List Bool → List Bool} {D : List Bool → ProductJoinCodeShape}
variable {S N P Q W : List Bool → ℕ}

private theorem scalarShape_comp {f : List Bool → List Bool} (h : ProductJoinCodeShape.Unary D)
    (hf : f ∈ FP) :
    ProductJoinCodeShape.Unary (D ∘ f) :=
  ⟨h.firstLetters.comp hf, h.secondLetters.comp hf, h.firstSize.comp hf,
    h.secondSize.comp hf, h.firstAnchor.comp hf, h.secondAnchor.comp hf⟩

private theorem scalarCapacity_unary (hd : ProductJoinCodeShape.Unary D) :
    UnaryFn fun q => (D q).capacity :=
  (hd.firstSize.add hd.firstSize).mul (hd.secondSize.add hd.secondSize)


private theorem productZeroPointS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hu : U ∈ FP) (hv : V ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hN : UnaryFn N) (hp : UnaryFn P) (hq : UnaryFn Q) :
    (fun q => productZeroPointS F (Z q) (C q) (X q) (Y q) (U q) (V q) (D q) (S q) (N q) (P q)
        (Q q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hR := (scalarCapacity_unary hd).lift
  have hm := (joinPointSizeS_unary hd.firstSize hp).lift
  have hn := (joinPointSizeS_unary hd.secondSize hq).lift
  have ha := (UnaryFn.idx.div hR).div hN.lift
  have ht := (UnaryFn.idx.div hR).mod hN.lift
  have hc := UnaryFn.idx.mod hR
  have hO := mem_FP_comp pairFst_mem_FP (productZeroOutputS_FP F hz hC hx hy hu hv hd hs hp hq)
  refine writeProductPointS_FP F (entry := fun q i a t j c =>
    let n := joinPointSizeS (D q).secondSize (Q q)
    let m := joinPointSizeS (D q).firstSize (P q)
    let O := productZeroOutputS F (Z q) (C q) (X q) (Y q) (U q) (V q) (D q) (S q) (P q) (Q q)
    if t = 0 then F.ent (Z q) O (m * n) (i * n + a) (j * n + c) else F.zero (Z q)) hz hd hp hq hN ?_
  exact FPPred.ite_mem_FP (FPPred.eq ht (UnaryFn.const 0))
    (F.ent_FP hZ' hO (hm.mul hn) (((ha.div hn).mul hn).add (ha.mod hn))
      (((hc.div hn).mul hn).add (hc.mod hn))) (F.zero_FP' hZ')

/-- Writing the zero-cost tables takes polynomial time. -/
theorem productZeroTablesS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hu : U ∈ FP) (hv : V ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hN : UnaryFn N) :
    (fun q => productZeroTablesS F (Z q) (C q) (X q) (Y q) (U q) (V q) (D q) (S q) (N q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hP := (hd.secondLetters.add (UnaryFn.const 2)).lift
  exact writeProductPointsS_FP F hz hd hN
    (productZeroPointS_FP F hZ' (mem_FP_comp pairFst_mem_FP hC) (mem_FP_comp pairFst_mem_FP hx)
      (mem_FP_comp pairFst_mem_FP hy) (mem_FP_comp pairFst_mem_FP hu)
          (mem_FP_comp pairFst_mem_FP hv)
      (scalarShape_comp hd pairFst_mem_FP) hs.lift hN.lift (UnaryFn.idx.div hP)
          (UnaryFn.idx.mod hP))


/-- The word width is polynomial-time in unary. -/
theorem scalarProductWordWidth_unary (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S)
    (hW : UnaryFn W) :
    UnaryFn fun q => scalarProductWordWidth (D q) (S q) (W q) :=
  (hW.add (((UnaryFn.const 2).mul hd.firstSize).mul hs)).add (UnaryFn.const 5)

private theorem fullProductRowOrderS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hu : U ∈ FP) (hv : V ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) (hW : UnaryFn W) :
    (fun q => fullProductRowOrderS F (Z q) (C q) (X q) (Y q) (U q) (V q)
      (CX q) (CY q) (D q) (S q) (W q)) ∈ FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hb := ((UnaryFn.const 2).mul hd.firstSize).mul hs
  have hU := scalarProductWordWidth_unary hd hs hW
  have hBorder := productBorderCodeS_FP F hz hC hu hv hd hs
  have hFull := productZeroBaseFullS_pred F hz hBorder hx hy hd (hs.add h1)
  have hInit := productZeroTablesS_FP F hz hC hx hy hu hv hd hs ((UnaryFn.const 6).mul hb)
  have hRun := productSignedOrderRunS_FP F hz hx hy hCX hCY hInit hd hb hU hW
  have hOk := FPPred.of_flag (getBit_mem_FP hRun h0)
  have hFin := Cobham.appendFn_mem_FP (constFn_mem_FP [true, true])
    (fitTo_mem_FP hU (take_mem_FP (drop_mem_FP hRun h1) hU))
  have hBad := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) (WordFn.zero hU)
  have hInf := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (WordFn.zero hU)
  exact FPPred.ite_mem_FP hFull (FPPred.ite_mem_FP hOk hFin hBad) hInf

/-- The order of one row takes polynomial time. -/
theorem productRowOrderS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hu : U ∈ FP) (hv : V ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) (hW : UnaryFn W) :
    (fun q => productRowOrderS F (Z q) (C q) (X q) (Y q) (U q) (V q)
      (CX q) (CY q) (D q) (S q) (W q)) ∈ FP :=
  FPPred.ite_mem_FP (productZeroBaseFullS_pred F hz hC hx hy hd hs)
    (fullProductRowOrderS_FP F hz hC hx hy hu hv hCX hCY hd hs hW)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false, false])
        (WordFn.zero (scalarProductWordWidth_unary hd hs hW)))


/-- The orders of a list of rows take polynomial time. -/
theorem productRowOrdersS_FP {R : List Bool → List Bool} {Count : List Bool → ℕ}
    (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hR : R ∈ FP) (hv : V ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) (hW : UnaryFn W) (hCount : UnaryFn Count) :
    (fun q => productRowOrdersS F (Z q) (C q) (X q) (Y q) (R q) (V q)
      (CX q) (CY q) (D q) (S q) (W q) (Count q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hu := blockOf_mem_FP (hs.mul (F.w_unary.comp hz)).lift
      (mem_FP_comp pairFst_mem_FP hR) UnaryFn.idx
  have hRows := fullProductRowOrderS_FP F hZ' (mem_FP_comp pairFst_mem_FP hC)
    (mem_FP_comp pairFst_mem_FP hx) (mem_FP_comp pairFst_mem_FP hy) hu
        (mem_FP_comp pairFst_mem_FP hv)
    (mem_FP_comp pairFst_mem_FP hCX) (mem_FP_comp pairFst_mem_FP hCY)
    (scalarShape_comp hd pairFst_mem_FP) hs.lift hW.lift
  exact FPPred.ite_mem_FP (productZeroBaseFullS_pred F hz hC hx hy hd hs)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (flatMap_range_mem_FP' hCount hRows))
    (constFn_mem_FP [false])

end Complexity

end Counting.FixedJoin
