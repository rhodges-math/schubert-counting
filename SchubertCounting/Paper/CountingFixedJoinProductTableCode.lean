
module

public import SchubertCounting.Paper.CountingFixedJoinPointCode
public import SchubertCounting.Paper.CountingFixedJoinWindowPacker
public import SchubertCounting.Paper.CountingFixedJoinPackedTables

/-! # Reading the selected windows for the two lists -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming Matrix

/-- Constant tuple dimensions for the rectangular grid of join points. -/
structure ProductJoinCodeShape where
  /-- The number of letters of the first tuple. -/
  firstLetters : ℕ
  /-- The number of letters of the second tuple. -/
  secondLetters : ℕ
  /-- The size of the matrices of the first tuple. -/
  firstSize : ℕ
  /-- The size of the matrices of the second tuple. -/
  secondSize : ℕ
  /-- The pivot position of the first tuple. -/
  firstAnchor : ℕ
  /-- The pivot position of the second tuple. -/
  secondAnchor : ℕ

namespace ProductJoinCodeShape

/-- Each pair has one window, padded to the largest joined square. -/
def capacity (d : ProductJoinCodeShape) : ℕ :=
  (d.firstSize + d.firstSize) * (d.secondSize + d.secondSize)

/-- The number of pairs of join points. -/
def points (d : ProductJoinCodeShape) : ℕ := (d.firstLetters + 2) * (d.secondLetters + 2)

/-- The shape of the solve for the first list at the join points `x`, `y`. -/
def firstSolve (d : ProductJoinCodeShape) (x y N b : ℕ) : JoinSolveShape :=
  ⟨d.firstLetters, d.firstSize, joinPointSizeS d.firstSize x, joinPointSizeS d.secondSize y,
    N, d.firstAnchor, b⟩

/-- The shape of the solve for the second list at the join point `y`. -/
def secondSolve (d : ProductJoinCodeShape) (y N b : ℕ) : JoinSolveShape :=
  ⟨d.secondLetters, d.secondSize, joinPointSizeS d.secondSize y, 1, N, d.secondAnchor, b⟩

end ProductJoinCodeShape

variable (F : FieldCode)

/-- Read a product coefficient in the original first-factor, second-factor order. -/
def productCoeffEntryS (z S : List Bool) (d : ProductJoinCodeShape)
    (x y N i a t j c : ℕ) : List Bool :=
  let C := d.capacity
  let q := joinPointSizeS d.secondSize y
  let X := coeffTableSlotS F z S C C N (x * (d.secondLetters + 2) + y)
  F.ent z X C ((i * q + a) * N + t) (j * q + c)


/-- A join stores the contraction in its upper-right block. -/
def productJoinRightColS (h p j : ℕ) : ℕ := if p = 0 then j else h + j

/-- Supply the first-list solve with matrix coefficients on the passive second factor. -/
def firstProductJoinWindowsS (z S : List Bool) (d : ProductJoinCodeShape)
    (x y N b : ℕ) : List Bool :=
  writeJoinWindowsS F z (d.firstSolve x y N b) fun p i t j u v =>
    productCoeffEntryS F z S d p y N i u t (productJoinRightColS d.firstSize p j) v

/-- Supply a second-list solve for one fixed pair of first-factor output indices. -/
def secondProductJoinWindowsS (z S : List Bool) (d : ProductJoinCodeShape)
    (x y N b i j : ℕ) : List Bool :=
  writeJoinWindowsS F z (d.secondSolve y N b) fun p a t c _ _ =>
    productCoeffEntryS F z S d x p N i a t j (productJoinRightColS d.secondSize p c)

/-- Each dimension or pivot position is polynomially bounded and computable in unary. -/
structure ProductJoinCodeShape.Unary (D : List Bool → ProductJoinCodeShape) : Prop where
  firstLetters : UnaryFn fun q => (D q).firstLetters
  secondLetters : UnaryFn fun q => (D q).secondLetters
  firstSize : UnaryFn fun q => (D q).firstSize
  secondSize : UnaryFn fun q => (D q).secondSize
  firstAnchor : UnaryFn fun q => (D q).firstAnchor
  secondAnchor : UnaryFn fun q => (D q).secondAnchor

private theorem ProductJoinCodeShape.Unary.lift {D : List Bool → ProductJoinCodeShape}
    (hd : ProductJoinCodeShape.Unary D) : ProductJoinCodeShape.Unary fun q => D (pairFst q) :=
  ⟨hd.firstLetters.lift, hd.secondLetters.lift, hd.firstSize.lift, hd.secondSize.lift,
    hd.firstAnchor.lift, hd.secondAnchor.lift⟩


section Complexity

variable {Z S : List Bool → List Bool} {D : List Bool → ProductJoinCodeShape}
variable {X Y N B I A T J C : List Bool → ℕ}

private theorem capacity_unary (hd : ProductJoinCodeShape.Unary D) :
    UnaryFn fun q => (D q).capacity :=
  (hd.firstSize.add hd.firstSize).mul (hd.secondSize.add hd.secondSize)

/-- Reading a product coefficient takes polynomial time. -/
theorem productCoeffEntryS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hx : UnaryFn X) (hy : UnaryFn Y) (hN : UnaryFn N) (hi : UnaryFn I) (ha : UnaryFn A)
    (ht : UnaryFn T) (hj : UnaryFn J) (hc : UnaryFn C) :
    (fun q => productCoeffEntryS F (Z q) (S q) (D q) (X q) (Y q) (N q)
      (I q) (A q) (T q) (J q) (C q)) ∈ FP := by
  have hdCap := capacity_unary hd
  have hq := joinPointSizeS_unary hd.secondSize hy
  have hp := (hx.mul (hd.secondLetters.add (UnaryFn.const 2))).add hy
  have hSlot := coeffTableSlotS_FP F hZ hS hdCap hdCap hN hp
  exact F.ent_FP hZ hSlot hdCap ((((hi.mul hq).add ha).mul hN).add ht) ((hj.mul hq).add hc)

private theorem productJoinRightColS_unary {h p j : List Bool → ℕ} (hh : UnaryFn h)
    (hp : UnaryFn p) (hj : UnaryFn j) :
    UnaryFn fun q => productJoinRightColS (h q) (p q) (j q) :=
  UnaryFn.ite (FPPred.eq hp (UnaryFn.const 0)) hj (hh.add hj)


/-- Writing the windows of the first-list solve takes polynomial time. -/
theorem firstProductJoinWindowsS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hx : UnaryFn X) (hy : UnaryFn Y) (hN : UnaryFn N) (hb : UnaryFn B) :
    (fun q => firstProductJoinWindowsS F (Z q) (S q) (D q) (X q) (Y q) (N q) (B q)) ∈ FP := by
  have hq := joinPointSizeS_unary hd.firstSize hx
  have hg := joinPointSizeS_unary hd.secondSize hy
  have hShape : JoinSolveShape.Unary (fun q => (D q).firstSolve (X q) (Y q) (N q) (B q)) :=
    ⟨hd.firstLetters, hd.firstSize, hq, hg, hN, hd.firstAnchor, hb⟩
  refine writeJoinWindowsS_FP F hZ hShape ?_
  have hc := (hd.firstSize.mul hg).lift
  have hRow := UnaryFn.idx.div hc
  have hCol := UnaryFn.idx.mod hc
  have hI := hRow.div hg.lift
  have hP := (hI.div hN.lift).div hd.firstSize.lift
  have hi := (hI.div hN.lift).mod hd.firstSize.lift
  have hj := productJoinRightColS_unary hd.firstSize.lift hP (hCol.div hg.lift)
  exact productCoeffEntryS_FP F (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hS)
    hd.lift hP hy.lift hN.lift hi (hRow.mod hg.lift) (hI.mod hN.lift) hj (hCol.mod hg.lift)

/-- Writing the windows of the second-list solve takes polynomial time. -/
theorem secondProductJoinWindowsS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hx : UnaryFn X) (hy : UnaryFn Y) (hN : UnaryFn N) (hb : UnaryFn B) (hi : UnaryFn I)
    (hj : UnaryFn J) :
    (fun q => secondProductJoinWindowsS F (Z q) (S q) (D q) (X q) (Y q) (N q) (B q) (I q)
        (J q)) ∈ FP := by
  have hq := joinPointSizeS_unary hd.secondSize hy
  have hOne := UnaryFn.const 1
  have hShape : JoinSolveShape.Unary (fun q => (D q).secondSolve (Y q) (N q) (B q)) :=
    ⟨hd.secondLetters, hd.secondSize, hq, hOne, hN, hd.secondAnchor, hb⟩
  refine writeJoinWindowsS_FP F hZ hShape ?_
  have hc := (hd.secondSize.mul hOne).lift
  have hRow := (UnaryFn.idx.div hc).div hOne
  have hCol := (UnaryFn.idx.mod hc).div hOne
  have hP := (hRow.div hN.lift).div hd.secondSize.lift
  have ha := (hRow.div hN.lift).mod hd.secondSize.lift
  have hC := productJoinRightColS_unary hd.secondSize.lift hP hCol
  exact productCoeffEntryS_FP F (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hS)
    hd.lift hx.lift hP hN.lift hi.lift ha (hRow.mod hN.lift) hj.lift hC

end Complexity

end Counting.FixedJoin
