module

public import SchubertCounting.Paper.CountingCoeffPathPointFactors
public import SchubertCounting.Paper.CountingCoeffPathOutputSelect

/-!
# Coded path columns

The path product uses uniformly padded factor systems. Its right endpoint inserts
the original input vector in the first column, so choosing that output column
gives the exact shape used by the rank scanner.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming LeadingCode

/-- The padded identity, or the original input vector in the first column. -/
def coeffPathInputEntS (F : FieldCode) (z source : List Bool) (n states slot i j : ℕ)
    (input : Bool) : List Bool :=
  if slot = 0 then
    if i < states then
      if i = j then F.one z
      else if states ≤ j ∧ i = j - states then F.negC z (F.one z)
      else F.zero z
    else if j < states then
      if input then
        if j = 0 then F.negC z (sysReadS F z source n 1 1 0 (i - states) n)
        else F.zero z
      else if i - states = j then F.one z else F.zero z
    else F.zero z
  else F.zero z

/-- A code of the padded identity or the padded original input endpoint. -/
def coeffPathInputS (F : FieldCode) (z source : List Bool) (g n states : ℕ)
    (input : Bool) : List Bool :=
  let w := states + n
  (List.range ((2 * g + 1) * (w * w))).flatMap fun i =>
    coeffPathInputEntS F z source n states (i / (w * w)) (i % (w * w) / w) (i % (w * w) % w) input

private theorem coeffPathInputEntS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {N S L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hN : UnaryFn N) (hS : UnaryFn S) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J)
    (input : Bool) :
    (fun w => coeffPathInputEntS F (Z w) (X w) (N w) (S w) (L w) (I w) (J w) input) ∈ FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hZero := F.zero_FP' hZ
  have hOne := F.one_FP' hZ
  have hNeg := F.negC_FP hZ hOne
  have hValue := F.negC_FP hZ (sysReadS_FP (F := F) hZ hX hN h1 h1 h0 (hI.sub hS) hN)
  have hEnd : (fun q => if input then
        if J q = 0 then F.negC (Z q) (sysReadS F (Z q) (X q) (N q) 1 1 0 (I q - S q) (N q))
        else F.zero (Z q)
      else if I q - S q = J q then F.one (Z q) else F.zero (Z q)) ∈ FP := by
    cases input
    · have he := FPPred.ite_mem_FP (FPPred.eq (hI.sub hS) hJ) hOne hZero
      simpa using he
    · have he := FPPred.ite_mem_FP (FPPred.eq hJ h0) hValue hZero
      simpa using he
  exact FPPred.ite_mem_FP (FPPred.eq hL h0)
    (FPPred.ite_mem_FP (FPPred.lt hI hS)
      (FPPred.ite_mem_FP (FPPred.eq hI hJ) hOne
        (FPPred.ite_mem_FP ((FPPred.le hS hJ).and (FPPred.eq hI (hJ.sub hS))) hNeg hZero))
      (FPPred.ite_mem_FP (FPPred.lt hJ hS) hEnd hZero)) hZero

/-- Writing the padded endpoint takes polynomial time. -/
theorem coeffPathInputS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {G N S : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hG : UnaryFn G) (hN : UnaryFn N) (hS : UnaryFn S) (input : Bool) :
    (fun w => coeffPathInputS F (Z w) (X w) (G w) (N w) (S w) input) ∈ FP := by
  have hw := hS.add hN
  have hw₂ := hw.mul hw
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hw₂)
    (coeffPathInputEntS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      hN.lift hS.lift (UnaryFn.idx.div hw₂.lift) ((UnaryFn.idx.mod hw₂.lift).div hw.lift)
      ((UnaryFn.idx.mod hw₂.lift).mod hw.lift) input)

/-- The padded inverse-block path factor has this many states. -/
def coeffPointPathFactorStates (s d : ℕ) : ℕ := s * d + (s + 2 * s)

/-- Every coded path column uses the same number of states for its padded length. -/
def coeffPointPathColumnStates (s d depth : ℕ) : ℕ :=
  coeffPathStates s (coeffPointPathFactorStates s d) s depth + (s + s)

private theorem coeffColumnPathChain_unary {B M N L : List Bool → ℕ}
    (hB : UnaryFn B) (hM : UnaryFn M) (hN : UnaryFn N) (hL : UnaryFn L) :
    UnaryFn (fun q => coeffPathStates (B q) (M q) (N q) (L q)) :=
  (hB.add (hL.mul (hN.add hM))).of_eq fun q => (coeffPathStates_eq (B q) (M q) (N q) (L q)).symm
/-- The padded column-state shape has a polynomial-time unary encoding. -/
theorem coeffPointPathColumnStates_unary {S D L : List Bool → ℕ}
    (hS : UnaryFn S) (hD : UnaryFn D) (hL : UnaryFn L) :
    UnaryFn fun q => coeffPointPathColumnStates (S q) (D q) (L q) :=
  (coeffColumnPathChain_unary hS ((hS.mul hD).add (hS.add ((UnaryFn.const 2).mul hS))) hS hL).add
    (hS.add hS)

/-- Build a numbered path column from the original pencil and the selected full tuple. -/
def coeffPointPathColumnS (F : FieldCode) (z source tuple word : List Bool)
    (s g h d alphabet depth : ℕ) : List Bool :=
  let m := coeffPointPathFactorStates s d
  let p := coeffPathStates s m s depth
  let hId := coeffPathInputS F z source g s m false
  let hStart := coeffPathInputS F z source g s s false
  let prod :=
    coeffPathWordProductS F z hStart word hId (coeffPointPathFactorS F z source tuple s g h d)
    g s m s alphabet depth false
  let endpoint := coeffPathInputS F z source g s s true
  coeffPathOutputSelectS F z (joinCode F z prod endpoint g p s s s s)
    g (coeffPointPathColumnStates s d depth) s s 1 0 0

end Counting
