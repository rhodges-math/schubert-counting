module

public import SchubertCounting.Paper.CountingFPNormRankKernelCodeSpec
public import SchubertCounting.Paper.CountingFPOptColumnFP
public import SchubertCounting.Paper.CountingFPOptEchelonSysFP

/-!
# Selecting the kernel projector's pivots

Select the first independent columns of the given output and the first independent
rows of that column basis. Their invertible minor gives the projector.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP OptFP

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)

/-- The coded kernel system, with pivot indices selected by rank. -/
def kernelLinFromS (z σ : List Bool) (m p q : ℕ) : List Bool :=
  let r := O.rankS z σ m p q
  let cols := colPivotSysIdx O z σ m p q
  let σ' := pickInputSysCode F z σ cols (G z) m p q r
  let rows := rankPivotSysIdx O z σ' m p r
  kernelLinS F z σ rows cols (G z) m p q r

variable {z : List Bool} {m p q : ℕ}
  (sys : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p))
  (hD : widthD (G z) (m + p) ≤ D z)
  {Qi : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0)}
  (hQ₁ : sys.square 0 * Qi = 1) (hQ₂ : Qi * sys.square 0 = 1)

end FPNormRank

end Counting

