module

public import SchubertCounting.Paper.CountingLinearizeAnchorInput
public import SchubertCounting.Paper.CountingAnchorBlockLemma

/-! # The pencil of `Lin(Σ)` and the update pencil

The algorithm of Theorem 6.12 reads the update pencil `blockCoeffs` of the anchor equations,
whose unknowns are the free entries of `S` and the updates of the schedule. Both pencils are
invertible at `qZ` exactly when `P_𝒜` is (Lemma 6.10 and `anchor_pencil`), and both recover the
blocks `(P P_𝒜⁻¹)_{p,a}` of (6.11) from their inverses.

* `isUnit_linSquare_iff_blockSquare`: the two pencils are invertible at `qZ` together.
* `linSquare_inv_eq_qOutput`: the block of `A(qZ)⁻¹` at `(g_p, g_a = T_a)` is the block
  `ρ_p B(qZ)⁻¹ σ_a` of the update pencil `B`.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Matrix Incidence OpTransfer CentralMultivar GaussSeries SkewFields VectorValuation
  OrderPrice BruhatIntervals.TypeA AnchorColumn Linearize

noncomputable section

variable {n : ℕ} {u v w : Equiv.Perm (Fin n)} {K : Type} [Field K] {h : ℕ}

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "F" => CoeffField u v w K h
local notation "Ixl" => ((Fin (linSize u v w) × Fin h) × Fin h)
local notation "Ix" => ((Fin (blockSize u v w) × Fin h) × Fin h)
local notation "Lbl" => Label n d

/-- The pencil of `Lin(Σ)` and the update pencil are invertible at `qZ` together. -/
theorem isUnit_linSquare_iff_blockSquare (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) :
    IsUnit (qSquare K h (blkVar u v w) (linCoeffs u v w K L)) ↔
      IsUnit (qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L))) :=
  (isUnit_linSquare_iff hz hz' L).trans (isUnit_blockSquare_coeff_iff u v w K h hz hz' L).symm

/-- **The two pencils give the same blocks.** The block of `A(qZ)⁻¹` in the row of `g_p` and
the column of `g_a = T_a` is the block `ρ_p B(qZ)⁻¹ σ_a` of the update pencil `B`, entry by
entry; both are `(P P_𝒜⁻¹)_{p,a}`. -/
theorem linSquare_inv_eq_qOutput (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) (Q : (Matrix Ixl Ixl F)ˣ)
    (hQ : Q.val = qSquare K h (blkVar u v w) (linCoeffs u v w K L)) (Q' : (Matrix Ix Ix F)ˣ)
    (hQ' : Q'.val = qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)))
    (p : LowerPos n) (a : AllowedPos ζ) (x y : Fin h × Fin h) :
    (Q⁻¹).val (((linUnk u v w).symm (.inl p), x.2), x.1)
        (((linEqn u v w).symm (.inl (.inl a)), y.2), y.1) =
      qOutput K h (blockRow u v w K p) (blockColumn u v w K a) (Q'⁻¹).val
        (((), x.2), x.1) (((), y.2), y.1) :=
  (lin_anchor_coeff hz hz' L Q hQ p a x y).symm.trans (anchor_input hz hz' L Q' hQ' p a x y)

end

end Counting.AnchorBlock
