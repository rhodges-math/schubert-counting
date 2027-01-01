module

public import SchubertCounting.Paper.CountingFPLeadingJoinCode

/-!
# Reading path rows and columns from a padded system

The state equations are left intact. Selecting a consecutive range of inputs or
outputs simply selects the corresponding bordered columns or rows.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming LeadingCode

/-- Keep the first `states` indices and shift the remaining indices by `start`. -/
def coeffPathSelectIdx (states start i : ℕ) : ℕ :=
  if i < states then i else i + start

private theorem coeffPathSelectIdx_unary {M O I : List Bool → ℕ}
    (hM : UnaryFn M) (hO : UnaryFn O) (hI : UnaryFn I) :
    UnaryFn fun q => coeffPathSelectIdx (M q) (O q) (I q) :=
  UnaryFn.ite (FPPred.lt hI hM) hI (hI.add hO)

/-- Select rows and columns of the output of a coded square-output affine system. -/
def coeffPathOutputSelectS (F : FieldCode) (z x : List Bool)
    (g states n rows cols rowStart colStart : ℕ) : List Bool :=
  let p := states + rows
  let q := states + cols
  (List.range ((2 * g + 1) * (p * q))).flatMap fun i =>
    sysReadS F z x states n n (i / (p * q))
      (coeffPathSelectIdx states rowStart (i % (p * q) / q))
      (coeffPathSelectIdx states colStart (i % (p * q) % q))

/-- The endpoint selection adds no states and is computable in polynomial time. -/
theorem coeffPathOutputSelectS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {G M N R C I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hG : UnaryFn G) (hM : UnaryFn M) (hN : UnaryFn N) (hR : UnaryFn R) (hC : UnaryFn C)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun w => coeffPathOutputSelectS F (Z w) (X w) (G w) (M w) (N w)
      (R w) (C w) (I w) (J w)) ∈ FP := by
  have hp := hM.add hR
  have hq := hM.add hC
  have hwidth := hp.mul hq
  have hx := UnaryFn.idx.mod hwidth.lift
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hwidth)
    (sysReadS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      hM.lift hN.lift hN.lift (UnaryFn.idx.div hwidth.lift)
      (coeffPathSelectIdx_unary hM.lift hI.lift (hx.div hq.lift))
      (coeffPathSelectIdx_unary hM.lift hJ.lift (hx.mod hq.lift)))

end Counting
