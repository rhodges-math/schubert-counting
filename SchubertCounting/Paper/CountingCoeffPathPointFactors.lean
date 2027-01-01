module

public import SchubertCounting.Paper.CountingCoeffPathPointCode
public import SchubertCounting.Paper.CountingCoeffPathWordProduct

/-!
# Coding the factors of a second-group path

A last-group coefficient is the output of an upper triangular first-group system.
Each path factor joins an inverse copy block to such a coefficient. A terminal
inverse block uses the same layout by taking the coefficient to be the identity.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming LeadingCode

/-- The bordered coefficients of a first-group realization of one last-group coefficient. -/
def coeffPointLetterEntS (F : FieldCode) (z source : List Bool)
    (s g h f slot i j : ℕ) : List Bool :=
  let n := 2 * s
  if i < s then
    if j < s then
      if slot = 0 ∧ i = j then F.one z else F.zero z
    else if j < n then
      if f = 0 then F.negC z (sysReadS F z source s 1 1 slot i (j - s))
      else if slot = 0 ∧ f ≤ h then
        F.negC z (sysReadS F z source s 1 1 (2 * (g + (f - 1)) + 1) i (j - s))
      else if slot = 0 ∧ f = h + 1 ∧ i = j - s then F.negC z (F.one z)
      else F.zero z
    else F.zero z
  else if i < n then
    if slot = 0 ∧ i = j then F.one z
    else if n ≤ j ∧ slot = 0 ∧ i - s = j - n then F.negC z (F.one z)
    else F.zero z
  else if j < s ∧ slot = 0 ∧ i - n = j then F.one z
  else F.zero z

/-- Code the constant or last-group letter coefficient. Index `h + 1` codes the identity. -/
def coeffPointLetterS (F : FieldCode) (z source : List Bool) (s g h f : ℕ) : List Bool :=
  let w := 2 * s + s
  (List.range ((2 * g + 1) * (w * w))).flatMap fun i =>
    coeffPointLetterEntS F z source s g h f (i / (w * w)) (i % (w * w) / w) (i % (w * w) % w)

private theorem coeffPointLetterEntS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {S G H A L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hA : UnaryFn A)
    (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun w => coeffPointLetterEntS F (Z w) (X w) (S w) (G w) (H w) (A w) (L w) (I w) (J w)) ∈
        FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have h2 := UnaryFn.const 2
  have hn := h2.mul hS
  have hZer := F.zero_FP' hZ
  have hOne := F.one_FP' hZ
  have hNeg := F.negC_FP hZ hOne
  have hSlot := FPPred.eq hL h0
  have hj := hJ.sub hS
  exact FPPred.ite_mem_FP (FPPred.lt hI hS)
    (FPPred.ite_mem_FP (FPPred.lt hJ hS)
      (FPPred.ite_mem_FP (hSlot.and (FPPred.eq hI hJ)) hOne hZer)
      (FPPred.ite_mem_FP (FPPred.lt hJ hn)
        (FPPred.ite_mem_FP (FPPred.eq hA h0)
          (F.negC_FP hZ (sysReadS_FP hZ hX hS h1 h1 hL hI hj))
          (FPPred.ite_mem_FP (hSlot.and (FPPred.le hA hH))
            (F.negC_FP hZ (sysReadS_FP hZ hX hS h1 h1
              ((h2.mul (hG.add (hA.sub h1))).add h1) hI hj))
            (FPPred.ite_mem_FP (hSlot.and ((FPPred.eq hA (hH.add h1)).and (FPPred.eq hI hj)))
              hNeg hZer))) hZer))
    (FPPred.ite_mem_FP (FPPred.lt hI hn)
      (FPPred.ite_mem_FP (hSlot.and (FPPred.eq hI hJ)) hOne
        (FPPred.ite_mem_FP ((FPPred.le hn hJ).and
          (hSlot.and (FPPred.eq (hI.sub hS) (hJ.sub hn)))) hNeg hZer))
      (FPPred.ite_mem_FP ((FPPred.lt hJ hS).and (hSlot.and
        (FPPred.eq (hI.sub hn) hJ))) hOne hZer))

/-- The coefficient system is constructed in polynomial time. -/
theorem coeffPointLetterS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {S G H A : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hA : UnaryFn A) :
    (fun w => coeffPointLetterS F (Z w) (X w) (S w) (G w) (H w) (A w)) ∈ FP := by
  have hw := ((UnaryFn.const 2).mul hS).add hS
  have hw₂ := hw.mul hw
  refine flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hw₂) ?_
  exact coeffPointLetterEntS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
    hS.lift hG.lift hH.lift hA.lift (UnaryFn.idx.div hw₂.lift)
    ((UnaryFn.idx.mod hw₂.lift).div hw.lift) ((UnaryFn.idx.mod hw₂.lift).mod hw.lift)

/-- Factor `(f,a,b)` is the ordered product of inverse block `(a,b)` and coefficient
`f`. The identity coefficient index gives the last factor of a path. -/
def coeffPointPathFactorS (F : FieldCode) (z source tuple : List Bool)
    (s g h d index : ℕ) : List Bool :=
  let k := d * d
  joinCode F z (coeffPointInverseBlockS F z source tuple s g h d
    (index % k / d) (index % k % d))
    (coeffPointLetterS F z source s g h (index / k)) g (s * d) s (2 * s) s s

/-- Reading one path factor takes polynomial time. -/
theorem coeffPointPathFactorS_FP {F : FieldCode} {Z X T : List Bool → List Bool}
    {S G H D I : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hT : T ∈ FP)
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hD : UnaryFn D) (hI : UnaryFn I) :
    (fun w => coeffPointPathFactorS F (Z w) (X w) (T w) (S w) (G w) (H w) (D w) (I w)) ∈ FP := by
  have hk := hD.mul hD
  exact joinCode_FP hZ
    (coeffPointInverseBlockS_FP hZ hX hT hS hG hH hD ((hI.mod hk).div hD) ((hI.mod hk).mod hD))
    (coeffPointLetterS_FP hZ hX hS hG hH (hI.div hk)) hG (hS.mul hD) hS
    ((UnaryFn.const 2).mul hS) hS hS

end Counting
