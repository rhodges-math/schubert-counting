
module

public import SchubertCounting.Paper.CountingFixedJoinProductUpdateCode
public import SchubertCounting.LinearProgramming.Vectors.Loop

/-! # The serialized signed digit step for two fixed tuples -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- Read the digit of the constant coefficient followed by the digits of the letters. -/
def joinDigitFlagsS (A : List Bool) (W t l : ℕ) (signStep : Bool) : List Bool :=
  (List.range (l + 1)).map fun j => orderCostBitS A W t j signStep

/-- Writing the digit flags takes polynomial time. -/
theorem joinDigitFlagsS_FP {A : List Bool → List Bool} {W T L : List Bool → ℕ}
    {B : List Bool → Bool} (hA : A ∈ FP) (hW : UnaryFn W) (hT : UnaryFn T) (hL : UnaryFn L)
    (hB : FPPred fun q => B q = true) :
    (fun q => joinDigitFlagsS (A q) (W q) (T q) (L q) (B q)) ∈ FP := by
  have hP := orderCostBitS_pred (mem_FP_comp pairFst_mem_FP hA) hW.lift hT.lift UnaryFn.idx
    (hB.comp pairFst_mem_FP)
  refine bitwise_mem_FP ((hL.add (UnaryFn.const 1)).replicate_mem_FP true) hP.flag_mem_FP ?_
  intro q j
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
      Bool.decide_eq_true]

/-- Keep the exact order and reduce precision when a list is empty. -/
def keepProductGroupS (z A S : List Bool) (d : ProductJoinCodeShape) (N M : ℕ) : List Bool :=
  [true] ++ A ++ dropCoeffTablesS F z S d.capacity d.capacity N M d.points 0


/-- Apply or skip the second-list solve and retain the intermediate precision. -/
def secondProductGroupS (z Y bits A S : List Bool) (d : ProductJoinCodeShape) (b correction : ℕ) :
    List Bool :=
  let N := 2 * (6 * b)
  let M := 9 * b
  if d.secondLetters = 0 then keepProductGroupS F z A S d N M
  else
    let R := secondProductUpdateS F z S Y bits d N b
    normalizeCoeffTablesS F z R A d.capacity d.capacity N M d.points 0 b correction

/-- Apply or skip the first-list solve and restore the loop precision. -/
def firstProductGroupS (z X bits A S : List Bool) (d : ProductJoinCodeShape) (b correction : ℕ) :
    List Bool :=
  let N := 9 * b
  let M := 6 * b
  if d.firstLetters = 0 then keepProductGroupS F z A S d N M
  else
    let R := firstProductUpdateS F z S X bits d N b
    normalizeCoeffTablesS F z R A d.capacity d.capacity N M d.points 0 b correction

/-- A valid state is a success bit, the signed order word, and the padded product windows.
Digit zero implements the sign update. Later steps read the ordinary bits from high to low. -/
def productSignedOrderStepS (z X Y costX costY state : List Bool) (d : ProductJoinCodeShape)
    (b U W t : ℕ) : List Bool :=
  if state[0]?.getD false then
    let order := (state.drop 1).take U
    let tables := state.drop (1 + U)
    let a := wadd order order
    let S := doubleCoeffTablesS F z tables d.capacity d.capacity (6 * b) d.points
    let correction := if t = 0 then 1 else 0
    let flagsY := joinDigitFlagsS costY W (t - 1) d.secondLetters (decide (t = 0))
    let middle := secondProductGroupS F z Y flagsY a S d b correction
    if middle[0]?.getD false then
      let flagsX := joinDigitFlagsS costX W (t - 1) d.firstLetters (decide (t = 0))
      firstProductGroupS F z X flagsX ((middle.drop 1).take U) (middle.drop (1 + U)) d b correction
    else [false]
  else [false]


section Complexity

variable {D : List Bool → ProductJoinCodeShape}
variable {Z A S X Y Bits CX CY State : List Bool → List Bool} {B C N M U W T : List Bool → ℕ}

private theorem digitCapacity_unary (hd : ProductJoinCodeShape.Unary D) :
    UnaryFn fun q => (D q).capacity :=
  (hd.firstSize.add hd.firstSize).mul (hd.secondSize.add hd.secondSize)

private theorem digitPoints_unary (hd : ProductJoinCodeShape.Unary D) :
    UnaryFn fun q => (D q).points :=
  (hd.firstLetters.add (UnaryFn.const 2)).mul (hd.secondLetters.add (UnaryFn.const 2))

private theorem keepProductGroupS_FP (hz : Z ∈ FP) (ha : A ∈ FP) (hs : S ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hN : UnaryFn N) (hM : UnaryFn M) :
    (fun q => keepProductGroupS F (Z q) (A q) (S q) (D q) (N q) (M q)) ∈ FP := by
  have hR := digitCapacity_unary hd
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) ha)
    (dropCoeffTablesS_FP F hz hs hR hR hN hM (digitPoints_unary hd) (UnaryFn.const 0))

private theorem secondProductGroupS_FP (hz : Z ∈ FP) (hy : Y ∈ FP) (hBits : Bits ∈ FP)
    (ha : A ∈ FP) (hs : S ∈ FP) (hd : ProductJoinCodeShape.Unary D) (hb : UnaryFn B)
    (hc : UnaryFn C) :
    (fun q => secondProductGroupS F (Z q) (Y q) (Bits q) (A q) (S q) (D q) (B q) (C q)) ∈ FP := by
  have hN := (UnaryFn.const 2).mul ((UnaryFn.const 6).mul hb)
  have hM := (UnaryFn.const 9).mul hb
  have hR := digitCapacity_unary hd
  have hP := digitPoints_unary hd
  have hRead := secondProductUpdateS_FP F hz hs hy hBits hd hN hb
  exact FPPred.ite_mem_FP (FPPred.eq hd.secondLetters (UnaryFn.const 0))
    (keepProductGroupS_FP F hz ha hs hd hN hM)
    (normalizeCoeffTablesS_FP F hz hRead ha hR hR hN hM hP (UnaryFn.const 0) hb hc)


private theorem firstProductGroupS_FP (hz : Z ∈ FP) (hx : X ∈ FP) (hBits : Bits ∈ FP)
    (ha : A ∈ FP) (hs : S ∈ FP) (hd : ProductJoinCodeShape.Unary D) (hb : UnaryFn B)
    (hc : UnaryFn C) :
    (fun q => firstProductGroupS F (Z q) (X q) (Bits q) (A q) (S q) (D q) (B q) (C q)) ∈ FP := by
  have hN := (UnaryFn.const 9).mul hb
  have hM := (UnaryFn.const 6).mul hb
  have hR := digitCapacity_unary hd
  have hP := digitPoints_unary hd
  have hRead := firstProductUpdateS_FP F hz hs hx hBits hd hN hb
  exact FPPred.ite_mem_FP (FPPred.eq hd.firstLetters (UnaryFn.const 0))
    (keepProductGroupS_FP F hz ha hs hd hN hM)
    (normalizeCoeffTablesS_FP F hz hRead ha hR hR hN hM hP (UnaryFn.const 0) hb hc)

/-- One step of the signed order loop takes polynomial time. -/
theorem productSignedOrderStepS_FP (hz : Z ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hState : State ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hb : UnaryFn B) (hU : UnaryFn U) (hW : UnaryFn W) (hT : UnaryFn T) :
    (fun q => productSignedOrderStepS F (Z q) (X q) (Y q) (CX q) (CY q) (State q) (D q)
      (B q) (U q) (W q) (T q)) ∈ FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hSign := FPPred.eq hT h0
  have hCorrection := UnaryFn.ite hSign h1 h0
  have hSignFlag : FPPred fun q => decide (T q = 0) = true :=
    hSign.of_iff fun _ => by simp
  have hA := take_mem_FP (drop_mem_FP hState h1) hU
  have hS := drop_mem_FP hState (h1.add hU)
  have hR := digitCapacity_unary hd
  have hDoubled :=
      doubleCoeffTablesS_FP F hz hS hR hR ((UnaryFn.const 6).mul hb) (digitPoints_unary hd)
  have hYBits := joinDigitFlagsS_FP hCY hW (hT.sub h1) hd.secondLetters hSignFlag
  have hXBits := joinDigitFlagsS_FP hCX hW (hT.sub h1) hd.firstLetters hSignFlag
  have hMid := secondProductGroupS_FP F hz hy hYBits (wadd_mem_FP hA hA) hDoubled hd hb hCorrection
  have hNext := firstProductGroupS_FP F hz hx hXBits (take_mem_FP (drop_mem_FP hMid h1) hU)
    (drop_mem_FP hMid (h1.add hU)) hd hb hCorrection
  exact FPPred.ite_mem_FP (FPPred.of_flag (getBit_mem_FP hState h0))
    (FPPred.ite_mem_FP (FPPred.of_flag (getBit_mem_FP hMid h0)) hNext (constFn_mem_FP [false]))
    (constFn_mem_FP [false])

end Complexity


/-- Fixed storage length for the signed order and the normalized coefficient grid. -/
def productOrderStateWidth (z : List Bool) (d : ProductJoinCodeShape) (b U : ℕ) : ℕ :=
  1 + U + d.points * coeffTableWidth F z d.capacity d.capacity (6 * b)

/-- Run a sign step and one step for each remaining position in the input cost words. -/
def productSignedOrderRunS (z X Y costX costY tables : List Bool) (d : ProductJoinCodeShape)
    (b U W : ℕ) : List Bool :=
  let size := productOrderStateWidth F z d b U
  let init := fitTo size ([true] ++ word U 0 ++ tables)
  loopN (fun t state =>
      fitTo size (productSignedOrderStepS F z X Y costX costY state d b U W t)) W init


private theorem productShape_comp {D : List Bool → ProductJoinCodeShape} {f : List Bool → List Bool}
    (h : ProductJoinCodeShape.Unary D) (hf : f ∈ FP) : ProductJoinCodeShape.Unary (D ∘ f) :=
  ⟨h.firstLetters.comp hf, h.secondLetters.comp hf, h.firstSize.comp hf,
    h.secondSize.comp hf, h.firstAnchor.comp hf, h.secondAnchor.comp hf⟩

/-- The signed order loop takes polynomial time. -/
theorem productSignedOrderRunS_FP {D : List Bool → ProductJoinCodeShape}
    {Z X Y CX CY S : List Bool → List Bool} {B U W : List Bool → ℕ}
    (hz : Z ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hs : S ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hb : UnaryFn B) (hU : UnaryFn U) (hW : UnaryFn W) :
    (fun q => productSignedOrderRunS F (Z q) (X q) (Y q) (CX q) (CY q) (S q) (D q)
      (B q) (U q) (W q)) ∈ FP := by
  have hR := digitCapacity_unary hd
  have hN := (UnaryFn.const 6).mul hb
  have hTables := (digitPoints_unary hd).mul (((hR.mul hN).mul hR).mul (F.w_unary.comp hz))
  have hSize : UnaryFn (fun q => productOrderStateWidth F (Z q) (D q) (B q) (U q)) :=
    ((UnaryFn.const 1).add hU).add hTables
  have hStep := productSignedOrderStepS_FP F (mem_FP_comp ctx₂_mem_FP hz)
      (mem_FP_comp ctx₂_mem_FP hx)
    (mem_FP_comp ctx₂_mem_FP hy) (mem_FP_comp ctx₂_mem_FP hCX) (mem_FP_comp ctx₂_mem_FP hCY)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (productShape_comp hd ctx₂_mem_FP)
    (hb.comp ctx₂_mem_FP) (hU.comp ctx₂_mem_FP) (hW.comp ctx₂_mem_FP) UnaryFn.idx
  have hInit := fitTo_mem_FP hSize
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (WordFn.zero hU)) hs)
  exact loopN_mem_FP (fitTo_mem_FP (hSize.comp ctx₂_mem_FP) hStep) hInit hW hSize
    (fun _ _ _ _ => length_fitTo _ _) (fun _ => length_fitTo _ _)

end Counting.FixedJoin
