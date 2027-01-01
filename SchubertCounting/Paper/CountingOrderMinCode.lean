module

public import SchubertCounting.Paper.CountingOrderMinDeleteCode
public import SchubertCounting.Paper.CountingScalarBlocks
public import SchubertCounting.Ellipsoid.WordSem

/-!
# The deletion algorithm for the minimum normalized determinant order

Start with a pencil of size `S` and the bound `N ≥ S` of Theorem 6.12, so that `h = h_0` stays
fixed. At each step, Theorem 6.12 (`productBlocksRawS`) tests whether the current evaluation
`A_α(X, Y)` is invertible and returns the minimum entry orders of all blocks of its inverse.
If it is singular we return `+∞`. Otherwise we take the first block `(r, c)` with a finite order
`d`, subtract `d` from a signed accumulator, and delete row `c` and column `r` of every coefficient
matrix. After `S` steps the accumulator is the normalized determinant order.

* `orderMinStepS`: one deletion step on a fixed-width state.
* `orderMinStateS`, `orderMinRawS`: the loop and its packed answer.
* `orderMinStateS_FP`: the loop runs in polynomial time.
-/

@[expose] public section

namespace Counting.OrderMin

open Complexity FPLinearAlgebra LinearProgramming FixedJoin ScalarBlocks

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- The signed width `U_n` of the minimum entry orders returned for a pencil of size `n`. -/
def orderMinBlockWidth (z : List Bool) (n W : ℕ) : ℕ :=
  scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z) n (W + 1)

/-- The signed width of the accumulator, enough for a sum of `S` block orders. -/
def orderMinWordWidth (z : List Bool) (S W : ℕ) : ℕ :=
  orderMinBlockWidth B hG hR hN z S W + S + 1

/-- The length of the code of a pencil of size `n`. -/
def orderMinCodeLen (G R : List Bool → ℕ) (z : List Bool) (n : ℕ) : ℕ :=
  (G z + R z + 1) * (n * n) * B.code.w z

/-- The state has a flag for `+∞`, the signed accumulator and the padded code of the pencil. -/
def orderMinCap (z : List Bool) (S W : ℕ) : ℕ :=
  1 + orderMinWordWidth B hG hR hN z S W + orderMinCodeLen B G R z S

/-- The first block `(q / n, q % n)` whose minimum entry order is finite. -/
def orderMinPick (U n : ℕ) (out : List Bool) : ℕ :=
  firstIdx (fun q => (blockAnswer U n out (q / n) (q % n))[1]?.getD false = true) (n * n)

/-- **One deletion step**: test the current pencil, pick a block `(r, c)` with finite order `d`,
subtract `d` and delete row `c` and column `r`. -/
def orderMinStepS (z CX CY : List Bool) (S W j : ℕ) (state : List Bool) : List Bool :=
  if state[0]?.getD false then state else
    let V := orderMinWordWidth B hG hR hN z S W
    let n := S - j
    let acc := (state.drop 1).take V
    let A := (state.drop (1 + V)).take (orderMinCodeLen B G R z n)
    let out := productBlocksRawS B hG hR hN z A CX CY n W
    if out[0]?.getD false then
      let U := orderMinBlockWidth B hG hR hN z n W
      let p := orderMinPick U n out
      let d := wordInt ((blockAnswer U n out (p / n) (p % n)).drop 2)
      [false] ++ wsub acc (word V d) ++
        deleteCodeS B.code z A (G z + R z + 1) n (p % n) (p / n)
    else [true] ++ acc

/-- The state after `S` deletion steps. -/
def orderMinStateS (z A CX CY : List Bool) (S W : ℕ) : List Bool :=
  let cap := orderMinCap B hG hR hN z S W
  loopN (fun j state => fitTo cap (orderMinStepS B hG hR hN z CX CY S W j state)) S
    (fitTo cap ([false] ++ word (orderMinWordWidth B hG hR hN z S W) 0 ++ A))

/-- **The deletion algorithm for the minimum normalized determinant order**: a finiteness flag and
the signed normalized determinant order. -/
def orderMinRawS (z A CX CY : List Bool) (S W : ℕ) : List Bool :=
  let V := orderMinWordWidth B hG hR hN z S W
  let state := orderMinStateS B hG hR hN z A CX CY S W
  if state[0]?.getD false then [true, false] ++ word V 0
  else [true, true] ++ (state.drop 1).take V

section Complexity

variable {Z A CX CY State : List Bool → List Bool} {S W J : List Bool → ℕ}

private theorem blockWidth_unary (hZ : Z ∈ FP) (hS : UnaryFn S) (hW : UnaryFn W) :
    UnaryFn fun q => orderMinBlockWidth B hG hR hN (Z q) (S q) (W q) := by
  have hShape := FoldedTupleShape.pairJoinShape_unary B hG hR hN
  have hShapeZ : ProductJoinCodeShape.Unary (FoldedTupleShape.pairJoinShape B hG hR hN ∘ Z) :=
    ⟨hShape.firstLetters.comp hZ, hShape.secondLetters.comp hZ, hShape.firstSize.comp hZ,
      hShape.secondSize.comp hZ, hShape.firstAnchor.comp hZ, hShape.secondAnchor.comp hZ⟩
  exact scalarProductWordWidth_unary hShapeZ hS (hW.add (UnaryFn.const 1))

private theorem wordWidth_unary (hZ : Z ∈ FP) (hS : UnaryFn S) (hW : UnaryFn W) :
    UnaryFn fun q => orderMinWordWidth B hG hR hN (Z q) (S q) (W q) :=
  ((blockWidth_unary B hG hR hN hZ hS hW).add hS).add (UnaryFn.const 1)

private theorem codeLen_unary (hG : UnaryFn G) (hR : UnaryFn R) (hZ : Z ∈ FP) (hS : UnaryFn S) :
    UnaryFn fun q => orderMinCodeLen B G R (Z q) (S q) :=
  ((((hG.comp hZ).add (hR.comp hZ)).add (UnaryFn.const 1)).mul (hS.mul hS)).mul
    (B.code.w_unary.comp hZ)

private theorem cap_unary (hZ : Z ∈ FP) (hS : UnaryFn S) (hW : UnaryFn W) :
    UnaryFn fun q => orderMinCap B hG hR hN (Z q) (S q) (W q) :=
  ((UnaryFn.const 1).add (wordWidth_unary B hG hR hN hZ hS hW)).add (codeLen_unary B hG hR hZ hS)

private theorem blocks_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) :
    (fun q => productBlocksRawS B hG hR hN (Z q) (A q) (CX q) (CY q) (S q) (W q)) ∈ FP := by
  have h1 : (fun q : List Bool => pairFst q) ∈ FP := pairFst_mem_FP
  have hHead := getBit_mem_FP (productColumnRawS_FP B hG hR hN hZ hA hCX hCY hS hW
    (UnaryFn.const 0)) (UnaryFn.const 0)
  exact Cobham.appendFn_mem_FP hHead (flatMap_range_mem_FP' hS
    (productColumnRawS_FP B hG hR hN (mem_FP_comp h1 hZ) (mem_FP_comp h1 hA)
      (mem_FP_comp h1 hCX) (mem_FP_comp h1 hCY) hS.lift hW.lift UnaryFn.index))

private theorem blockAnswer_FP {O : List Bool → List Bool} {U n Rr Cc : List Bool → ℕ}
    (hO : O ∈ FP) (hU : UnaryFn U) (hn : UnaryFn n) (hr : UnaryFn Rr) (hc : UnaryFn Cc) :
    (fun q => blockAnswer (U q) (n q) (O q) (Rr q) (Cc q)) ∈ FP := by
  have hU2 := hU.add (UnaryFn.const 2)
  exact blockOf_mem_FP hU2 (drop_mem_FP (blockOf_mem_FP ((UnaryFn.const 1).add (hn.mul hU2))
    (drop_mem_FP hO (UnaryFn.const 1)) hc) (UnaryFn.const 1)) hr

private theorem pick_unary {O : List Bool → List Bool} {U n : List Bool → ℕ}
    (hO : O ∈ FP) (hU : UnaryFn U) (hn : UnaryFn n) :
    UnaryFn fun q => orderMinPick (U q) (n q) (O q) := by
  have h1 : (fun q : List Bool => pairFst q) ∈ FP := pairFst_mem_FP
  exact UnaryFn.firstIdx_of_iff (hn.mul hn)
    (FPPred.of_flag (getBit_mem_FP (blockAnswer_FP (mem_FP_comp h1 hO) hU.lift hn.lift
      (UnaryFn.idx.div hn.lift) (UnaryFn.idx.mod hn.lift)) (UnaryFn.const 1)))
    (fun q i _ => by simp)

private theorem stepS_FP (hZ : Z ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP) (hState : State ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) (hJ : UnaryFn J) :
    (fun q => orderMinStepS B hG hR hN (Z q) (CX q) (CY q) (S q) (W q) (J q) (State q)) ∈ FP := by
  have h1 := UnaryFn.const 1
  have hV := wordWidth_unary B hG hR hN hZ hS hW
  have hn := hS.sub hJ
  have hAcc := take_mem_FP (drop_mem_FP hState h1) hV
  have hA := take_mem_FP (drop_mem_FP hState (h1.add hV)) (codeLen_unary B hG hR hZ hn)
  have hOut := blocks_FP B hG hR hN hZ hA hCX hCY hn hW
  have hU := blockWidth_unary B hG hR hN hZ hn hW
  have hp := pick_unary hOut hU hn
  have hAns := blockAnswer_FP hOut hU hn (hp.div hn) (hp.mod hn)
  have hd := Ellipsoid.WordFn.wordInt hV (drop_mem_FP hAns (UnaryFn.const 2)) (fun q => by
    simp only [List.length_drop, ScalarBlocks.blockAnswer, length_blockOf, Nat.add_sub_cancel]
    have := scalarProductWordWidth_mono (FoldedTupleShape.pairJoinShape B hG hR hN (Z q))
      (W q + 1) (Nat.sub_le (S q) (J q))
    simp only [orderMinWordWidth, orderMinBlockWidth]
    omega)
  have hWord := wsub_mem_FP hAcc hd
  have hDel := deleteCodeS_FP (F := B.code) hZ hA (((hG.comp hZ).add (hR.comp hZ)).add h1) hn
    (hp.mod hn) (hp.div hn)
  have hGood := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hWord) hDel
  have hTop := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hAcc
  exact FPPred.ite_mem_FP (FPPred.of_flag (getBit_mem_FP hState (UnaryFn.const 0))) hState
    (FPPred.ite_mem_FP (FPPred.of_flag (getBit_mem_FP hOut (UnaryFn.const 0))) hGood hTop)

/-- The state after all deletion steps is computed in polynomial time. -/
theorem orderMinStateS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hCX : CX ∈ FP) (hCY : CY ∈ FP)
    (hS : UnaryFn S) (hW : UnaryFn W) :
    (fun q => orderMinStateS B hG hR hN (Z q) (A q) (CX q) (CY q) (S q) (W q)) ∈ FP := by
  have hV := wordWidth_unary B hG hR hN hZ hS hW
  have hCap := cap_unary B hG hR hN hZ hS hW
  have hInit := fitTo_mem_FP hCap (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (WordFn.zero hV)) hA)
  have hStep := stepS_FP B hG hR hN (mem_FP_comp ctx₂_mem_FP hZ) (mem_FP_comp ctx₂_mem_FP hCX)
    (mem_FP_comp ctx₂_mem_FP hCY) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (hS.comp ctx₂_mem_FP) (hW.comp ctx₂_mem_FP) UnaryFn.idx
  exact loopN_mem_FP (fitTo_mem_FP (hCap.comp ctx₂_mem_FP) hStep) hInit hS hCap
    (fun _ _ _ _ => length_fitTo _ _) (fun _ => length_fitTo _ _)

end Complexity

end

end Counting.OrderMin
