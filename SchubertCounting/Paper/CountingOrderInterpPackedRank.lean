module

public import SchubertCounting.Paper.CountingOrderInterpRankInput

/-! # The tabular rank run on a packed affine system -/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPFields FPLinearAlgebra LeadingCode Matrix SkewFields SkewFP

variable {D G H M P Q : List Bool → ℕ} {T : List Bool → List Bool}
  (hDpos : ∀ z, 0 < D z) (hD : UnaryFn D) (hT : T ∈ FP)
  (hG : UnaryFn G) (hH : UnaryFn H) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)

/-- Shape of the two-group rank run on a square padding of the bordered system. -/
def samplePackedRankShape : TabRankShape where
  baseDim := D
  baseTable := T
  g := G
  e := fun z => H z + 1
  m := fun z => max (M z + P z) (M z + Q z) + max (M z + P z) (M z + Q z)
  n := fun z => max (M z + P z) (M z + Q z)
  baseDim_pos := hDpos
  baseDim_unary := hD
  baseTable_FP := hT
  g_unary := hG
  e_unary := hH.add (UnaryFn.const 1)
  m_unary := let hN := (hM.add hP).max (hM.add hQ); hN.add hN
  n_unary := (hM.add hP).max (hM.add hQ)

local notation "R" => samplePackedRankShape hDpos hD hT hG hH hM hP hQ

/-- Apply the tabular rank run to the padded bordered input and remove the state dimension. -/
noncomputable def samplePackedRankS (σ : List Bool → List Bool) (z : List Bool) : ℕ :=
  (R).rankS (fun w => sampleRankSystemsS (R).base w (σ w) (G w) (H w) (M w) (P w) (Q w)) z -
    M z

/-- The packed rank routine takes polynomial time in unary dimensions and the system code. -/
theorem samplePackedRankS_unary {σ : List Bool → List Bool} (hσ : σ ∈ FP) :
    UnaryFn (samplePackedRankS hDpos hD hT hG hH hM hP hQ σ) := by
  have hSys := sampleRankSystemsS_FP (R).base id_mem_FP hσ hG hH hM hP hQ
  exact ((R).rankS_unary _ hSys).sub hM

/-- The coded rank before subtraction is exactly the two-group rank of the padded positive pencil.
-/
theorem samplePackedRankS_eq (σ : List Bool → List Bool) (z : List Bool)
    (hv : ValidTab (TabRankShape.rankPrime z) (D z) (T z))
    (sys : LinSystem ((R).base.K z) (Fin (G z + H z)) (Fin (M z)) (Fin (Q z)) (Fin (P z)))
    (hσ : σ z = sysCode (R).base z sys) :
    samplePackedRankS hDpos hD hT hG hH hM hP hQ σ z =
      rightRank (evalDivisionPencil TwoGroupField.const
        (sampleRankPositivePencil (R).base sys) TwoGroupField.letter) - M z := by
  classical
  let C := sampleRankPositivePencil (R).base sys
  let L (f : Fin (H z + 1)) := domainRankSys (lastGroupCoeffAffine C (finSuccEquiv (H z) f))
  let X w := sampleRankSystemsS (R).base w (σ w) (G w) (H w) (M w) (P w) (Q w)
  have hCode : X z = sysListCode (R).base z (G z) ((R).m z) ((R).n z) L := by
    change sampleRankSystemsS (R).base z (σ z) (G z) (H z) (M z) (P z) (Q z) = _
    rw [hσ]
    exact sampleRankSystemsS_eq (R).base sys
  have hReal (f : Fin (H z + 1)) := lastGroupCoeff_sys C (finSuccEquiv (H z) f)
  choose Qi h₁ h₂ hCoeff using hReal
  change (R).rankS X z - M z = _
  rw [evalDivisionPencil_twoGroup_eq]
  exact congrArg (fun r : ℕ => r - M z) ((R).rankRun_affine_eq X z hv
    (finSuccEquiv (H z)).symm (lastGroupCoeffSkew C) L Qi hCode h₁ h₂ hCoeff)

end Counting.FPNormRank
