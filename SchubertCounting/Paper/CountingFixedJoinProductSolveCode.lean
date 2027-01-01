
module

public import SchubertCounting.Paper.CountingFixedJoinProductTableCode
public import SchubertCounting.Paper.CountingFixedJoinCostWord
public import SchubertCounting.Paper.CountingFPNormRankCode

/-! # Executable coefficient solves at each product join point -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- The output of the first-list solve with the whole passive second factor. -/
def firstProductJoinReadS (z S X bits : List Bool) (d : ProductJoinCodeShape)
    (x y N b : ℕ) : List Bool :=
  blockedJoinReadS F z (firstProductJoinWindowsS F z S d x y N b)
    (joinTupleCodeS F z X d.firstSize d.firstLetters x d.firstAnchor) bits (d.firstSolve x y N b)

/-- The output of the second-list solve at a selected first-factor entry. -/
def secondProductJoinReadS (z S Y bits : List Bool) (d : ProductJoinCodeShape)
    (x y N b i j : ℕ) : List Bool :=
  blockedJoinReadS F z (secondProductJoinWindowsS F z S d x y N b i j)
    (joinTupleCodeS F z Y d.secondSize d.secondLetters y d.secondAnchor) bits (d.secondSolve y N b)

/-- The fixed tuple from the folded construction is already in the required layout. -/
theorem baseTupleEntryS_subCode {z : List Bool} {l h : ℕ}
    (T : Fin l → Matrix (Fin h) (Fin h) (F.K z)) (k : Fin l) (i j : Fin h) :
    baseTupleEntryS F z (FPNormRank.subCode F z l h T) h k.val i.val j.val = F.enc z (T k i j) := by
  have he := FPNormRank.ryS_subCode (F := F) (z := z) T k.isLt i.isLt j.isLt
  unfold baseTupleEntryS FieldCode.ent
  unfold FPNormRank.ryS at he
  rw [show (k.val * h + i.val) * h + j.val = k.val * (h * h) + (i.val * h + j.val) by ring]
  simpa only [FPNormRank.yAt, k.isLt, i.isLt, j.isLt, and_self, dite_true] using he

section Complexity

variable {Z S X Y Bits : List Bool → List Bool} {D : List Bool → ProductJoinCodeShape}
variable {P Q N B I J : List Bool → ℕ}

/-- Reading a window of the first-list solve takes polynomial time. -/
theorem firstProductJoinReadS_FP (hz : Z ∈ FP) (hs : S ∈ FP) (hx : X ∈ FP)
    (hBits : Bits ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hp : UnaryFn P) (hq : UnaryFn Q) (hN : UnaryFn N) (hb : UnaryFn B) :
    (fun v => firstProductJoinReadS F (Z v) (S v) (X v) (Bits v) (D v) (P v) (Q v) (N v)
        (B v)) ∈ FP := by
  have hShape : JoinSolveShape.Unary (fun v => (D v).firstSolve (P v) (Q v) (N v) (B v)) :=
    ⟨hd.firstLetters, hd.firstSize, joinPointSizeS_unary hd.firstSize hp,
      joinPointSizeS_unary hd.secondSize hq, hN, hd.firstAnchor, hb⟩
  exact blockedJoinReadS_FP F hz (firstProductJoinWindowsS_FP F hz hs hd hp hq hN hb)
    (joinTupleCodeS_FP F hz hx hd.firstSize hd.firstLetters hp hd.firstAnchor) hBits hShape

/-- Reading a window of the second-list solve takes polynomial time. -/
theorem secondProductJoinReadS_FP (hz : Z ∈ FP) (hs : S ∈ FP) (hy : Y ∈ FP)
    (hBits : Bits ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hp : UnaryFn P) (hq : UnaryFn Q) (hN : UnaryFn N) (hb : UnaryFn B) (hi : UnaryFn I)
    (hj : UnaryFn J) :
    (fun v => secondProductJoinReadS F (Z v) (S v) (Y v) (Bits v) (D v)
      (P v) (Q v) (N v) (B v) (I v) (J v)) ∈ FP := by
  have hShape : JoinSolveShape.Unary (fun v => (D v).secondSolve (Q v) (N v) (B v)) :=
    ⟨hd.secondLetters, hd.secondSize, joinPointSizeS_unary hd.secondSize hq,
      UnaryFn.const 1, hN, hd.secondAnchor, hb⟩
  exact blockedJoinReadS_FP F hz (secondProductJoinWindowsS_FP F hz hs hd hp hq hN hb hi hj)
    (joinTupleCodeS_FP F hz hy hd.secondSize hd.secondLetters hq hd.secondAnchor) hBits hShape

end Complexity

end Counting.FixedJoin
