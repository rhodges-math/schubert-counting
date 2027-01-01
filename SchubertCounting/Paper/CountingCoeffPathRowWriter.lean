module

public import SchubertCounting.Paper.CountingCoeffPathColumnWriter

/-!
# Coded path rows

Read the reversed factor indices right to left. Each nonterminal factor has
its coefficient on the left. The product starts with the given output row.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming LeadingCode

/-- One coded entry of the output row block: in the constant slot, `(I  -I)` in the first `n`
rows and the output row read from the source in row `n`; zero in the other slots. -/
def coeffPathRowEndEntS (F : FieldCode) (z source : List Bool) (n slot i j : ℕ) : List Bool :=
  if slot = 0 then
    if i < n then
      if i = j then F.one z
      else if n ≤ j ∧ i = j - n then F.negC z (F.one z)
      else F.zero z
    else if i = n ∧ j < n then sysReadS F z source n 1 1 0 n j
    else F.zero z
  else F.zero z

/-- The coded output row of a path, entry by entry over all slots. -/
def coeffPathRowEndS (F : FieldCode) (z source : List Bool) (g n : ℕ) : List Bool :=
  let w := n + n
  (List.range ((2 * g + 1) * (w * w))).flatMap fun i =>
    coeffPathRowEndEntS F z source n (i / (w * w)) (i % (w * w) / w) (i % (w * w) % w)

private theorem coeffPathRowEndEntS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {N L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hN : UnaryFn N) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun w => coeffPathRowEndEntS F (Z w) (X w) (N w) (L w) (I w) (J w)) ∈ FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hZero := F.zero_FP' hZ
  have hOne := F.one_FP' hZ
  exact FPPred.ite_mem_FP (FPPred.eq hL h0)
    (FPPred.ite_mem_FP (FPPred.lt hI hN)
      (FPPred.ite_mem_FP (FPPred.eq hI hJ) hOne
        (FPPred.ite_mem_FP ((FPPred.le hN hJ).and (FPPred.eq hI (hJ.sub hN)))
          (F.negC_FP hZ hOne) hZero))
      (FPPred.ite_mem_FP ((FPPred.eq hI hN).and (FPPred.lt hJ hN))
        (sysReadS_FP hZ hX hN h1 h1 h0 hN hJ) hZero)) hZero

/-- Writing the output row takes polynomial time. -/
theorem coeffPathRowEndS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {G N : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hG : UnaryFn G) (hN : UnaryFn N) :
    (fun w => coeffPathRowEndS F (Z w) (X w) (G w) (N w)) ∈ FP := by
  have hw := hN.add hN
  have hw₂ := hw.mul hw
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hw₂)
    (coeffPathRowEndEntS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      hN.lift (UnaryFn.idx.div hw₂.lift) ((UnaryFn.idx.mod hw₂.lift).div hw.lift)
      ((UnaryFn.idx.mod hw₂.lift).mod hw.lift))

/-- The number of states of a coded path-row factor. -/
def coeffPointRowFactorStates (s d : ℕ) : ℕ := 2 * s + (s + s * d)

/-- The coded path-row factor at a packed index: a letter joined with an inverse-block entry. -/
def coeffPointPathRowFactorS (F : FieldCode) (z source tuple : List Bool)
    (s g h d index : ℕ) : List Bool :=
  let k := d * d
  joinCode F z (coeffPointLetterS F z source s g h (index / k))
    (coeffPointInverseBlockS F z source tuple s g h d (index % k / d) (index % k % d))
    g (2 * s) s (s * d) s s

private theorem coeffPointPathRowFactorS_FP {F : FieldCode} {Z X T : List Bool → List Bool}
    {S G H D I : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hT : T ∈ FP)
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hD : UnaryFn D) (hI : UnaryFn I) :
    (fun w => coeffPointPathRowFactorS F (Z w) (X w) (T w) (S w) (G w) (H w) (D w) (I w)) ∈ FP := by
  have hk := hD.mul hD
  exact joinCode_FP hZ (coeffPointLetterS_FP hZ hX hS hG hH (hI.div hk))
    (coeffPointInverseBlockS_FP hZ hX hT hS hG hH hD ((hI.mod hk).div hD) ((hI.mod hk).mod hD))
    hG ((UnaryFn.const 2).mul hS) hS (hS.mul hD) hS hS

/-- The uniform state count of a padded coded path row. -/
def coeffPointPathRowStates (s d depth : ℕ) : ℕ :=
  coeffPathStates s (coeffPointRowFactorStates s d) s depth

private theorem coeffPointRowFactorStates_unary {S D : List Bool → ℕ}
    (hS : UnaryFn S) (hD : UnaryFn D) :
    UnaryFn fun q => coeffPointRowFactorStates (S q) (D q) :=
  ((UnaryFn.const 2).mul hS).add (hS.add (hS.mul hD))

/-- The path row state count is polynomial-time in unary. -/
theorem coeffPointPathRowStates_unary {S D L : List Bool → ℕ}
    (hS : UnaryFn S) (hD : UnaryFn D) (hL : UnaryFn L) :
    UnaryFn fun q => coeffPointPathRowStates (S q) (D q) (L q) :=
  (hS.add (hL.mul (hS.add (coeffPointRowFactorStates_unary hS hD)))).of_eq fun q =>
    (coeffPathStates_eq (S q) (coeffPointRowFactorStates (S q) (D q)) (S q) (L q)).symm

/-- Build the path row from the original pencil and the selected point. -/
def coeffPointPathRowS (F : FieldCode) (z source tuple word : List Bool)
    (s g h d alphabet depth : ℕ) : List Bool :=
  let m := coeffPointRowFactorStates s d
  let hId := coeffPathInputS F z source g s m false
  let hStart := coeffPathRowEndS F z source g s
  let prod := coeffPathWordProductS F z hStart word hId
    (coeffPointPathRowFactorS F z source tuple s g h d) g s m s alphabet depth true
  coeffPathOutputSelectS F z prod g (coeffPointPathRowStates s d depth) s 1 s 0 0

end Counting
