module

public import SchubertCounting.Paper.CountingFPNormRankCode
public import SchubertCounting.Paper.CountingFPLeadingJoinCode

/-!
# Coding a first-group inverse block at a last-group point

The square of the first-group system is the evaluated two-group square, in state
and copy order. Its ends select one input copy and one output copy, giving the
corresponding block of the inverse without computing any rational entries.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra FPNormRank LeadingCode LinearProgramming

/-- One first-group coefficient of the square after a last-group substitution. -/
def coeffPointSquareEntS (F : FieldCode) (z source tuple : List Bool)
    (s g h d slot i j : ℕ) : List Bool :=
  let base := if i % d = j % d then sysReadS F z source s 1 1 slot (i / d) (j / d) else F.zero z
  if slot = 0 then
    F.addC z base (F.sumC z (fun f =>
      F.mul z (sysReadS F z source s 1 1 (2 * (g + f) + 1) (i / d) (j / d))
        (ryS F z tuple d f (i % d) (j % d))) h)
  else base

/-- One bordered coefficient of the system representing an inverse copy block. -/
def coeffPointInverseEntS (F : FieldCode) (z source tuple : List Bool)
    (s g h d a b slot i j : ℕ) : List Bool :=
  let n := s * d
  if i < n then
    if j < n then coeffPointSquareEntS F z source tuple s g h d slot i j
    else if slot = 0 ∧ i / d = j - n ∧ i % d = b then F.negC z (F.one z)
    else F.zero z
  else if j < n ∧ slot = 0 ∧ i - n = j / d ∧ j % d = a then F.one z
  else F.zero z

/-- The first-group code for the inverse block at copies `a` and `b`. -/
def coeffPointInverseBlockS (F : FieldCode) (z source tuple : List Bool)
    (s g h d a b : ℕ) : List Bool :=
  let width := s * d + s
  (List.range ((2 * g + 1) * (width * width))).flatMap fun v =>
    coeffPointInverseEntS F z source tuple s g h d a b
      (v / (width * width)) (v % (width * width) / width) (v % (width * width) % width)

private theorem coeffPointSquareEntS_FP {F : FieldCode} {Z X T : List Bool → List Bool}
    {S G H D L I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hT : T ∈ FP)
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hD : UnaryFn D)
    (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun w => coeffPointSquareEntS F (Z w) (X w) (T w)
      (S w) (G w) (H w) (D w) (L w) (I w) (J w)) ∈ FP := by
  have h1 := UnaryFn.const 1
  have h2 := UnaryFn.const 2
  have hi := hI.div hD
  have hj := hJ.div hD
  have ha := hI.mod hD
  have hb := hJ.mod hD
  have hbase := FPPred.ite_mem_FP (FPPred.eq ha hb) (sysReadS_FP (F := F) hZ hX hS h1 h1 hL hi hj)
    (F.zero_FP' hZ)
  have hSum := F.sumC_FP hZ hH (g := fun w f =>
    F.mul (Z w) (sysReadS F (Z w) (X w) (S w) 1 1 (2 * (G w + f) + 1)
      (I w / D w) (J w / D w)) (ryS F (Z w) (T w) (D w) f (I w % D w) (J w % D w)))
    (F.mul_FP (mem_FP_comp pairFst_mem_FP hZ)
      (sysReadS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
        hS.lift h1 h1 ((h2.mul (hG.lift.add UnaryFn.idx)).add h1) hi.lift hj.lift)
      (ryS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hT)
        hD.lift UnaryFn.idx ha.lift hb.lift))
  exact FPPred.ite_mem_FP (FPPred.eq hL (UnaryFn.const 0)) (F.addC_FP hZ hbase hSum) hbase

private theorem coeffPointInverseEntS_FP {F : FieldCode} {Z X T : List Bool → List Bool}
    {S G H D A B L I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hT : T ∈ FP)
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hD : UnaryFn D)
    (hA : UnaryFn A) (hB : UnaryFn B) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun w => coeffPointInverseEntS F (Z w) (X w) (T w)
      (S w) (G w) (H w) (D w) (A w) (B w) (L w) (I w) (J w)) ∈ FP := by
  have hn := hS.mul hD
  have h0 := FPPred.eq hL (UnaryFn.const 0)
  have hz := F.zero_FP' hZ
  exact FPPred.ite_mem_FP (FPPred.lt hI hn)
    (FPPred.ite_mem_FP (FPPred.lt hJ hn)
      (coeffPointSquareEntS_FP hZ hX hT hS hG hH hD hL hI hJ)
      (FPPred.ite_mem_FP (h0.and ((FPPred.eq (hI.div hD) (hJ.sub hn)).and
        (FPPred.eq (hI.mod hD) hB))) (F.negC_FP hZ (F.one_FP' hZ)) hz))
    (FPPred.ite_mem_FP ((FPPred.lt hJ hn).and (h0.and ((FPPred.eq (hI.sub hn) (hJ.div hD)).and
      (FPPred.eq (hJ.mod hD) hA)))) (F.one_FP' hZ) hz)

/-- The inverse block is coded in polynomial time from the original system and the full point. -/
theorem coeffPointInverseBlockS_FP {F : FieldCode} {Z X T : List Bool → List Bool}
    {S G H D A B : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hT : T ∈ FP)
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hD : UnaryFn D)
    (hA : UnaryFn A) (hB : UnaryFn B) :
    (fun w => coeffPointInverseBlockS F (Z w) (X w) (T w) (S w) (G w) (H w) (D w) (A w) (B w)) ∈
        FP := by
  have hw := (hS.mul hD).add hS
  have hw₂ := hw.mul hw
  refine flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hw₂) ?_
  exact coeffPointInverseEntS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
    (mem_FP_comp pairFst_mem_FP hT) hS.lift hG.lift hH.lift hD.lift hA.lift hB.lift
    (UnaryFn.idx.div hw₂.lift) ((UnaryFn.idx.mod hw₂.lift).div hw.lift)
    ((UnaryFn.idx.mod hw₂.lift).mod hw.lift)

end Counting
