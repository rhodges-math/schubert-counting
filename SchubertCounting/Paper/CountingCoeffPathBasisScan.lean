module

public import SchubertCounting.Paper.CountingFPOptRetainScan
public import SchubertCounting.Paper.CountingFPOptCompletionCandidates

/-!
# A bounded coded search for path bases

Each round scans the current paths followed by their one-letter extensions. The rank
test retains the original path code whenever its column or row adds to the span.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming SkewFP CanonFP FPNormRank OptFP

/-- The width `d + 1 + d * (d * (2 * g + 1))` of the packed list of retained paths. -/
def coeffPathBasisWidth (g d : ℕ) : ℕ := d + 1 + d * (d * (2 * g + 1))

/-- Read a retained path or its extension, without altering the factor codes. -/
def coeffPathBasisCandidateS (g d : ℕ) (paths : List Bool) (i : ℕ) : List Bool :=
  if i < uval paths then wordAt g d paths i
  else completionCandS true g d paths (i - uval paths + 1)

/-- Scan the paths and one extension of each by every numbered letter. -/
def coeffPathBasisRoundS (g d : ℕ) (paths : List Bool)
    (test : List Bool → List Bool → Bool) : List Bool :=
  retainScanS g d ((1 + 2 * g) * uval paths) (coeffPathBasisCandidateS g d paths) test

private theorem coeffPathBasisCandidateS_FP {G D I : List Bool → ℕ} {P : List Bool → List Bool}
    (hG : UnaryFn G) (hD : UnaryFn D) (hI : UnaryFn I) (hP : P ∈ FP) :
    (fun q => coeffPathBasisCandidateS (G q) (D q) (P q) (I q)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.lt hI (uval_unary hP))
    (wordAt_FP hG hD hP hI)
    (completionCandS_FP true hG hD hP ((hI.sub (uval_unary hP)).add (UnaryFn.const 1)))

/-- The candidate scan is polynomial-time given a polynomial-time independence test. -/
theorem coeffPathBasisRoundS_FP {G D : List Bool → ℕ} {P : List Bool → List Bool}
    {test : List Bool → List Bool → List Bool → Bool}
    (hG : UnaryFn G) (hD : UnaryFn D) (hP : P ∈ FP)
    (hT : ∀ {Z A V : List Bool → List Bool}, Z ∈ FP → A ∈ FP → V ∈ FP →
      FPPred fun q => test (Z q) (A q) (V q) = true) :
    (fun q => coeffPathBasisRoundS (G q) (D q) (P q) (test q)) ∈ FP := by
  exact retainScanS_FP hG hD (((UnaryFn.const 1).add ((UnaryFn.const 2).mul hG)).mul
    (uval_unary hP)) (coeffPathBasisCandidateS_FP hG.lift hD.lift UnaryFn.idx
    (mem_FP_comp pairFst_mem_FP hP)) hT

/-- Repeat the path closure rounds starting with a packed independent seed list. -/
def coeffPathBasisClosureS (g d rounds : ℕ) (seed : List Bool)
    (test : List Bool → List Bool → Bool) : List Bool :=
  loopN (fun _ paths => coeffPathBasisRoundS g d paths test) rounds
    (fitTo (coeffPathBasisWidth g d) seed)

/-- The repeated path search is polynomial-time with a unary number of rounds. -/
theorem coeffPathBasisClosureS_FP {G D R : List Bool → ℕ} {P : List Bool → List Bool}
    {test : List Bool → List Bool → List Bool → Bool}
    (hG : UnaryFn G) (hD : UnaryFn D) (hR : UnaryFn R) (hP : P ∈ FP)
    (hT : ∀ {Z A V : List Bool → List Bool}, Z ∈ FP → A ∈ FP → V ∈ FP →
      FPPred fun q => test (Z q) (A q) (V q) = true) :
    (fun q => coeffPathBasisClosureS (G q) (D q) (R q) (P q) (test q)) ∈ FP := by
  have hWidth : UnaryFn fun q => coeffPathBasisWidth (G q) (D q) :=
    ((hD.add (UnaryFn.const 1)).add
      (hD.mul (hD.mul (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)))))
  have hA : (fun q : List Bool => pairSnd (pairFst q)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  refine loopN_mem_FP (step := fun q _ paths =>
    coeffPathBasisRoundS (G q) (D q) paths (test q)) ?_
    (fitTo_mem_FP hWidth hP) hR hWidth ?_ (fun q => length_fitTo _ _)
  · apply coeffPathBasisRoundS_FP (test := fun w => test (pairFst (pairFst w)))
      hG.lift.lift hD.lift.lift hA
    intro Z A V hZ hA hV
    have hZ₁ : (fun q => pairFst (Z q)) ∈ FP := mem_FP_comp hZ pairFst_mem_FP
    have hZ' : (fun q => pairFst (pairFst (Z q))) ∈ FP := mem_FP_comp hZ₁ pairFst_mem_FP
    exact hT hZ' hA hV
  · intro q i s _
    exact length_retainScanS _ _ _ _ _

end Counting
