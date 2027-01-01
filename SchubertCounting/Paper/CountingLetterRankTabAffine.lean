module

public import SchubertCounting.Paper.CountingLetterRankTabRun
public import SchubertCounting.Paper.CountingLetterRankFull

/-! # Affine rank from the tabular rank run

The rank loop reads its coefficients in numerical order. Relabeling these
coefficients as the affine constant and free letters preserves the coefficient
image of every right subspace and hence the generic pencil rank.
-/

@[expose] public section

namespace Counting.FPNormRank.TabRankShape

open Complexity FPFields FPLinearAlgebra LinearProgramming SkewFields SkewFP Matrix Module

noncomputable section

private theorem defect_equiv {E F G : Type*} [DivisionRing E] {s : ℕ}
    (e : F ≃ G) (C : G → Matrix (Fin s) (Fin s) E)
    (L : Submodule Eᵐᵒᵖ (Fin s → E)) : defect (C ∘ e) L = defect C L := by
  have h : imgSum (C ∘ e) L = imgSum C L := by
    unfold imgSum
    exact e.iSup_comp (g := fun i => L.map (mulVecRight (C i)))
  rw [defect, defect, h]

variable (Q : TabRankShape) (σ : List Bool → List Bool)

/-- With any ordering of the affine coefficients, the coded rank is the rank in the free
extension of the coefficient skew field. -/
theorem rankRun_affine_eq (z : List Bool)
    (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z))
    {κ : Type} [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] (e : Option κ ≃ Fin (Q.e z))
    (C : Option κ → Matrix (Fin (Q.n z)) (Fin (Q.n z)) (SkewD (Q.base.K z) (Q.g z)))
    (sys : Fin (Q.e z) → LinSystem (Q.base.K z) (Fin (Q.g z)) (Fin (Q.m z))
      (Fin (Q.n z)) (Fin (Q.n z)))
    (Qi : Fin (Q.e z) → Matrix (Fin (Q.m z)) (Fin (Q.m z))
      (SeriesField (Q.base.K z) (Fin (Q.g z)) 0))
    (hCode : σ z = sysListCode Q.base z (Q.g z) (Q.m z) (Q.n z) sys)
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (hC : ∀ f, (C (e.symm f)).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0) :
    Q.rankS σ z =
      rightRank (evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter) := by
  let A := evalDivisionPencil FreeExtension.coeffIncl C FreeExtension.letter
  obtain ⟨_, _, _, _, _, _, _, L, hL⟩ :=
    Q.rankRun_spec σ z hv (C ∘ e.symm) sys Qi hCode h₁ h₂ hC
  obtain ⟨_, _, ht, hmax, _⟩ := hL
  simp only [defect_equiv] at ht hmax
  have h := letterNullity_freeExtension C
  obtain ⟨U, hU⟩ := h.1
  change (rightNullity A : ℤ) = defect C U at hU
  have hle : (rightNullity A : ℤ) ≤ defect C L := hU.trans_le (hmax U)
  have hge : defect C L ≤ rightNullity A := h.2 ⟨L, rfl⟩
  have hd := rightRank_add_rightNullity A
  rw [Fintype.card_fin] at hd
  change Q.rankS σ z = rightRank A
  omega

end

end Counting.FPNormRank.TabRankShape
