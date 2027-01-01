module

public import SchubertCounting.Paper.CountingFixedJoinZeroPencilCode
public import SchubertCounting.FPLinearAlgebra.ZModCode

/-! # Packed row and column prefixes for the determinant algorithm -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- A prefix index is stored in a fixed-width unary block. -/
def productPrefixIndexS (s : ℕ) (table : List Bool) (i : ℕ) : ℕ :=
  uval (blockOf s table i)

/-- Replace one index in a table of \(s\) prefix positions. -/
def productPrefixStoreS (s j : ℕ) (table : List Bool) (p : ℕ) : List Bool :=
  (List.range s).flatMap fun i =>
    if i = j then ucode s (min p s) else blockOf s table i

/-- The prefix index at position `i` after replacing the index at position `j` by `p`. -/
def productPrefixNextIndexS (s j : ℕ) (table : List Bool) (p i : ℕ) : ℕ :=
  if i = j then p else productPrefixIndexS s table i

/-- Keep the selected rows and columns, and append one row and column at the end. -/
def productPrefixMinorS (z C rows cols : List Bool) (d : ProductJoinCodeShape)
    (s j a b : ℕ) : List Bool :=
  let n := j + 1
  let nn := n * n
  (List.range ((d.firstLetters + d.secondLetters + 1) * nn)).flatMap fun t =>
    fitTo (F.w z) (affineCoefficientS F z C s (t / nn)
      (productPrefixNextIndexS s j rows a (t % nn / n))
      (productPrefixNextIndexS s j cols b (t % nn % n)))

/-- Neither of the added indices occurs in the portion of its table already in use. -/
def productPrefixFreshS (rows cols : List Bool) (s j a b : ℕ) : Bool :=
  decide (firstIdx (fun i => productPrefixIndexS s rows i = a ∨
    productPrefixIndexS s cols i = b) j = j)

/-- Test one pair in row-major order, including its ordinary fullness test. -/
def productPrefixCandidateS (z C X Y rows cols : List Bool) (d : ProductJoinCodeShape)
    (s j p : ℕ) : Bool :=
  productPrefixFreshS rows cols s j (p / s) (p % s) &&
    productZeroBaseFullS F z (productPrefixMinorS F z C rows cols d s j (p / s) (p % s))
      X Y d (j + 1)

/-- The first suitable row and column pair, with \(s^2\) reserved for failure. -/
def productPrefixSelectS (z C X Y rows cols : List Bool) (d : ProductJoinCodeShape)
    (s j : ℕ) : ℕ :=
  firstIdx (fun p => productPrefixCandidateS F z C X Y rows cols d s j p = true) (s * s)

/-- The coordinate vector of the newest row or column. -/
def productPrefixPivotS (z : List Bool) (j : ℕ) : List Bool :=
  (List.range (j + 1)).flatMap fun i => if i = j then F.one z else F.zero z

section Complexity

variable {D : List Bool → ProductJoinCodeShape} {Z C X Y R T : List Bool → List Bool}
variable {S J P A B I : List Bool → ℕ}

/-- Changing the input to a polynomial-time shape preserves its unary bounds. -/
theorem ProductJoinCodeShape.Unary.comp {f : List Bool → List Bool}
    (h : ProductJoinCodeShape.Unary D) (hf : f ∈ FP) : ProductJoinCodeShape.Unary (D ∘ f) :=
  ⟨h.firstLetters.comp hf, h.secondLetters.comp hf, h.firstSize.comp hf,
    h.secondSize.comp hf, h.firstAnchor.comp hf, h.secondAnchor.comp hf⟩

/-- Reading a prefix index is polynomial-time in unary. -/
theorem productPrefixIndexS_unary (hs : UnaryFn S) (hr : R ∈ FP) (hi : UnaryFn I) :
    UnaryFn fun q => productPrefixIndexS (S q) (R q) (I q) :=
  uval_unary (blockOf_mem_FP hs hr hi)

/-- Storing a prefix takes polynomial time. -/
theorem productPrefixStoreS_FP (hs : UnaryFn S) (hj : UnaryFn J) (hr : R ∈ FP) (hp : UnaryFn P) :
    (fun q => productPrefixStoreS (S q) (J q) (R q) (P q)) ∈ FP := by
  exact flatMap_range_mem_FP' hs
    (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx hj.lift)
      (ucode_FP hs.lift (hp.lift.min hs.lift))
      (blockOf_mem_FP hs.lift (mem_FP_comp pairFst_mem_FP hr) UnaryFn.idx))

private theorem productPrefixNextIndexS_unary (hs : UnaryFn S) (hj : UnaryFn J)
    (hr : R ∈ FP) (hp : UnaryFn P) (hi : UnaryFn I) :
    UnaryFn fun q => productPrefixNextIndexS (S q) (J q) (R q) (P q) (I q) :=
  UnaryFn.ite (FPPred.eq hi hj) hp (productPrefixIndexS_unary hs hr hi)

/-- Writing a prefix minor takes polynomial time. -/
theorem productPrefixMinorS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hr : R ∈ FP) (ht : T ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) (hj : UnaryFn J)
    (ha : UnaryFn A) (hb : UnaryFn B) :
    (fun q => productPrefixMinorS F (Z q) (C q) (R q) (T q) (D q) (S q) (J q) (A q)
        (B q)) ∈ FP := by
  have hn := hj.add (UnaryFn.const 1)
  have hnn := hn.mul hn
  have hl := (hd.firstLetters.add hd.secondLetters).add (UnaryFn.const 1)
  have hz' := mem_FP_comp pairFst_mem_FP hz
  have hC' := mem_FP_comp pairFst_mem_FP hC
  have hi := productPrefixNextIndexS_unary hs.lift hj.lift (mem_FP_comp pairFst_mem_FP hr)
    ha.lift ((UnaryFn.idx.mod hnn.lift).div hn.lift)
  have hc := productPrefixNextIndexS_unary hs.lift hj.lift (mem_FP_comp pairFst_mem_FP ht)
    hb.lift ((UnaryFn.idx.mod hnn.lift).mod hn.lift)
  exact flatMap_range_mem_FP' (hl.mul hnn) (fitTo_mem_FP (F.w_unary.comp hz')
    (affineCoefficientS_FP F hz' hC' hs.lift (UnaryFn.idx.div hnn.lift) hi hc))

private theorem productPrefixFreshS_pred (hr : R ∈ FP) (ht : T ∈ FP)
    (hs : UnaryFn S) (hj : UnaryFn J) (ha : UnaryFn A) (hb : UnaryFn B) :
    FPPred fun q => productPrefixFreshS (R q) (T q) (S q) (J q) (A q) (B q) = true := by
  have hi := productPrefixIndexS_unary hs.lift (mem_FP_comp pairFst_mem_FP hr) UnaryFn.idx
  have hk := productPrefixIndexS_unary hs.lift (mem_FP_comp pairFst_mem_FP ht) UnaryFn.idx
  have hScan := UnaryFn.firstIdx_of_iff
    (p := fun q i => productPrefixIndexS (S q) (R q) i = A q ∨
        productPrefixIndexS (S q) (T q) i = B q)
    hj ((FPPred.eq hi ha.lift).or (FPPred.eq hk hb.lift))
        (fun q i _ => by simp [Function.comp_apply])
  exact (FPPred.eq hScan hj).of_iff fun _ => by simp [productPrefixFreshS]

private theorem productPrefixCandidateS_pred (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hr : R ∈ FP) (ht : T ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hj : UnaryFn J) (hp : UnaryFn P) :
    FPPred fun q => productPrefixCandidateS F (Z q) (C q) (X q) (Y q) (R q) (T q)
      (D q) (S q) (J q) (P q) = true := by
  have ha := hp.div hs
  have hb := hp.mod hs
  refine ((productPrefixFreshS_pred hr ht hs hj ha hb).and
    (productZeroBaseFullS_pred F hz (productPrefixMinorS_FP F hz hC hr ht hd hs hj ha hb)
      hx hy hd (hj.add (UnaryFn.const 1)))).of_iff fun q => ?_
  simp [productPrefixCandidateS, Bool.and_eq_true]

/-- Selecting the next pivot of a prefix is polynomial-time in unary. -/
theorem productPrefixSelectS_unary (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hr : R ∈ FP) (ht : T ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hj : UnaryFn J) :
    UnaryFn fun q => productPrefixSelectS F (Z q) (C q) (X q) (Y q) (R q) (T q)
      (D q) (S q) (J q) :=
  UnaryFn.firstIdx_of_iff (hs.mul hs)
    (productPrefixCandidateS_pred F (mem_FP_comp pairFst_mem_FP hz) (mem_FP_comp pairFst_mem_FP hC)
      (mem_FP_comp pairFst_mem_FP hx) (mem_FP_comp pairFst_mem_FP hy)
      (mem_FP_comp pairFst_mem_FP hr) (mem_FP_comp pairFst_mem_FP ht)
      (hd.comp pairFst_mem_FP) hs.lift hj.lift UnaryFn.idx)
    (fun q i _ => by simp [Function.comp_apply])

/-- Writing the pivot vector takes polynomial time. -/
theorem productPrefixPivotS_FP (hz : Z ∈ FP) (hj : UnaryFn J) :
    (fun q => productPrefixPivotS F (Z q) (J q)) ∈ FP := by
  have hz' := mem_FP_comp pairFst_mem_FP hz
  exact flatMap_range_mem_FP' (hj.add (UnaryFn.const 1))
    (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx hj.lift) (F.one_FP' hz') (F.zero_FP' hz'))

end Complexity

end Counting.FixedJoin
