module

public import SchubertCounting.Paper.CountingLetterRankTabField
public import SchubertCounting.Paper.CountingFPNormRankWidth
public import SchubertCounting.Paper.CountingFPRoundBridge

/-! # Represented coefficient systems over the working field

Extend each coefficient of a coded affine system by padding its coordinates in
the working field. The original rank loop's uniform state bound controls the
canonical calculations after this scalar extension.
-/

@[expose] public section

namespace Counting.FPNormRank.TabRankShape

open Complexity FPFields FPLinearAlgebra LinearProgramming SkewFields SkewFP

noncomputable section

variable (Q : TabRankShape)

/-- A uniform elimination width for queries in the rank loop. -/
def width (z : List Bool) : ℕ := algoRankWidth (Q.g z) (Q.e z) (Q.m z) (Q.n z)

/-- The elimination width is polynomial-time in unary. -/
theorem width_unary : UnaryFn Q.width :=
  algoRankWidth_unary Q.g_unary Q.e_unary Q.m_unary Q.n_unary

/-- Every query within the capacity of the rank loop fits the elimination width. -/
theorem rankWidth_le (z : List Bool) {h : ℕ} (hh : h ≤ algoQueryCap (Q.n z)) :
    widthD (Q.g z) (Q.e z * (Q.m z * h) + Q.n z * h) ≤ Q.width z :=
  widthD_le_algoRankWidth hh

/-- The coefficient arithmetic used by the rank loop. -/
def ops : CanonOps Q.working Q.g Q.width :=
  CanonFP.magnusCanonOps Q.working Q.g_unary Q.width_unary

/-- Extend every coefficient entry in a list of represented systems. -/
def liftSystemsS (σ z : List Bool) : List Bool :=
  roundMapCodes (Q.base.w z) (Q.e z * sysLen (Q.g z) (Q.m z) (Q.n z))
    (liftCoords (rankPrime z) (Q.baseDim z) (Q.workDim z)) σ

/-- Lifting all coefficient entries is polynomial-time. -/
theorem liftSystemsS_FP {σ : List Bool → List Bool} (hσ : σ ∈ FP) :
    (fun z => Q.liftSystemsS (σ z) z) ∈ FP := by
  have hw := Q.m_unary.add Q.n_unary
  have hlen := (((UnaryFn.const 2).mul Q.g_unary).add (UnaryFn.const 1)).mul (hw.mul hw)
  exact roundMapCodes_FP
    (Map := fun z => liftCoords (rankPrime z) (Q.baseDim z) (Q.workDim z)) Q.base.w_unary
    (Q.e_unary.mul hlen) id_mem_FP hσ
    (fun hZ hA => liftCoords_FP (UnaryFn.const 2) (Q.baseDim_unary.comp hZ)
      (Q.workDim_unary.comp hZ) hA)

/-- Lifting the coefficient code gives the system evaluated over the working field. -/
theorem liftSystemsS_eq (z : List Bool)
    (φ : Q.base.K z →+* Q.working.K z)
    (hφ : ∀ a, liftCoords (rankPrime z) (Q.baseDim z) (Q.workDim z) (Q.base.enc z a) =
      Q.working.enc z (φ a))
    (S : Fin (Q.e z) → LinSystem (Q.base.K z) (Fin (Q.g z))
      (Fin (Q.m z)) (Fin (Q.n z)) (Fin (Q.n z))) :
    Q.liftSystemsS (sysListCode Q.base z (Q.g z) (Q.m z) (Q.n z) S) z =
      sysListCode Q.working z (Q.g z) (Q.m z) (Q.n z) (fun f => OptFP.mapLin φ (S f)) :=
  roundMapCodes_sysListCode Q.base Q.working z z φ S _ hφ

end

end Counting.FPNormRank.TabRankShape
