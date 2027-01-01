module

public import SchubertCounting.Paper.CountingFPNormRankKernelFrom

/-! # Kernel projector code with a two-group rank callback -/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming OptFP

variable {F : FieldCode} (G : List Bool → ℕ)
  (rank : List Bool → List Bool → ℕ → ℕ → ℕ → ℕ)

/-- The rank callback is polynomial-time in all numerical dimensions. -/
def SampleAffineRankFP : Prop :=
  ∀ {Z X : List Bool → List Bool} {M P Q : List Bool → ℕ},
    Z ∈ FP → X ∈ FP → UnaryFn M → UnaryFn P → UnaryFn Q →
      UnaryFn fun z => rank (Z z) (X z) (M z) (P z) (Q z)

/-- Use the rank of each masked column prefix to read the selected independent columns. -/
def sampleKernelColumnS (z σ : List Bool) (m p q j : ℕ) : ℕ :=
  rankPivotIdx (fun t => rank z
    (pickInputSysCode F z σ (fun i => if i < t then i else q) (G z) m p q q) m p q) q j

/-- Read independent rows of the selected column system by rank queries. -/
def sampleKernelRowS (z σ : List Bool) (m p q j : ℕ) : ℕ :=
  rankPivotIdx (fun t => rank z (rowPrefixSysCode F z σ (G z) m p q t) m p q) p j

/-- Form the existing kernel projector block system using two-group pivot selection. -/
def sampleKernelLinFromRankS (z σ : List Bool) (m p q : ℕ) : List Bool :=
  let r := rank z σ m p q
  let cols := sampleKernelColumnS (F := F) G rank z σ m p q
  let trimmed := pickInputSysCode F z σ cols (G z) m p q r
  let rows := sampleKernelRowS (F := F) G rank z trimmed m p r
  kernelLinS F z σ rows cols (G z) m p q r

variable (hG : UnaryFn G) (hRank : SampleAffineRankFP rank)

include hG hRank in
private theorem sampleKernelColumn_unary
    {Z X : List Bool → List Bool} {M P Q J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hJ : UnaryFn J) :
    UnaryFn fun w => sampleKernelColumnS (F := F) G rank (Z w) (X w) (M w) (P w) (Q w) (J w) := by
  apply rankPivotIdx_unary hQ hJ
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have hPick := pickInputSysCode_FP (F := F)
    (Idx := fun y i => if i < (pairSnd y).length then i else Q (pairFst y))
    hZ' hX' (hG.comp hZ') hM.lift hP.lift hQ.lift hQ.lift
    (fun hI => UnaryFn.ite (FPPred.lt hI UnaryFn.index.lift) hI hQ.lift.lift)
  exact hRank hZ' hPick hM.lift hP.lift hQ.lift

include hG hRank in
private theorem sampleKernelRow_unary
    {Z X : List Bool → List Bool} {M P Q J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hJ : UnaryFn J) :
    UnaryFn fun w => sampleKernelRowS (F := F) G rank (Z w) (X w) (M w) (P w) (Q w) (J w) := by
  apply rankPivotIdx_unary hP hJ
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  exact hRank hZ'
    (rowPrefixSysCode_FP F hZ' hX' (hG.comp hZ') hM.lift hP.lift hQ.lift UnaryFn.index)
    hM.lift hP.lift hQ.lift

end Counting.FPNormRank
