module

public import SchubertCounting.Paper.CountingAnchorBlockCoeff
public import SchubertCounting.Paper.CountingOpCoeffTransfer

/-!
# Lemma 6.10: the anchor pencil

The pencil `A` (`blockCoeffs` at the observations `anchorObs ζ L`), with rows `ρ_p` selecting the
original unknown `G_p` and columns `σ_a` selecting the anchor equation `G_a = T_a`, has size at
most `M + n d`; `A(qZ)` is full exactly when `P_𝒜` is invertible over `F(q)`, `F = K(𝐗, 𝐘)`;
and then (6.11) `(P P_𝒜⁻¹)_{p,a} = ρ_p A(qZ)⁻¹ σ_a` holds.

The letters act on `Mat_h` with the first list on the second tensor factor, so the entry of
`ρ_p A(qZ)⁻¹ σ_a` in position `((b₁, a₁), (b₂, a₂))` is the entry of `(P P_𝒜⁻¹)_{p,a}` in
position `((a₁, b₁), (a₂, b₂))`, the coefficient of `(T_a)_{a₂ b₂}` in `(G_p)_{a₁ b₁}`.

* `anchor_input`: **(6.11)**.
* `anchor_pencil`: **Lemma 6.10**.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Matrix Incidence OpTransfer CentralMultivar GaussSeries SkewFields VectorValuation
  OrderPrice BruhatIntervals.TypeA AnchorColumn Finset

noncomputable section

variable {n : ℕ} {u v w : Equiv.Perm (Fin n)} {K : Type} [Field K] {h : ℕ}

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "F" => CoeffField u v w K h
local notation "Ix" => ((Fin (blockSize u v w) × Fin h) × Fin h)
local notation "Lbl" => Label n d

/-- **Equation (6.11).** If `A(qZ)` is full, then every block `(P P_𝒜⁻¹)_{p,a}` is the block
`ρ_p A(qZ)⁻¹ σ_a`, with the two tensor factors interchanged: the entry of `(P P_𝒜⁻¹)_{p,a}` in
position `(x, y)` is the entry of `ρ_p A(qZ)⁻¹ σ_a` in position `(x.swap, y.swap)`. -/
theorem anchor_input (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) (Q : (Matrix Ix Ix F)ˣ)
    (hQ : Q.val = qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)))
    (p : LowerPos n) (a : AllowedPos ζ) (x y : Fin h × Fin h) :
    opCoeff u v w K h L (p, x) (a, y) =
      qOutput K h (blockRow u v w K p) (blockColumn u v w K a) (Q⁻¹).val
        (((), x.2), x.1) (((), y.2), y.1) :=
  (qOutput_coeff hz hz' L Q hQ p a x.2 x.1 y.2 y.1).symm

/-- **Lemma 6.10.** The pencil `A` (`blockCoeffs`, written in polynomial time by
`AnchorPencil.pencilCode_FP`, see `blockPencilCode_eq`) has size at most `M + n d`; for every
`h`, `A(qZ)` is full exactly when `P_𝒜` is invertible over `K(𝐗, 𝐘)(q)`; and then (6.11)
`(P P_𝒜⁻¹)_{p,a} = ρ_p A(qZ)⁻¹ σ_a` holds for every lower position `p` and anchor `a`. -/
theorem anchor_pencil (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) :
    blockSize u v w ≤ M + n * d ∧
      (IsUnit (qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L))) ↔
        IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))) ∧
      ∀ Q : (Matrix Ix Ix F)ˣ,
        Q.val = qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)) →
        ∀ (p : LowerPos n) (a : AllowedPos ζ) (x y : Fin h × Fin h),
          opCoeff u v w K h L (p, x) (a, y) =
            qOutput K h (blockRow u v w K p) (blockColumn u v w K a) (Q⁻¹).val
              (((), x.2), x.1) (((), y.2), y.1) :=
  ⟨blockSize_le u v w, isUnit_blockSquare_coeff_iff u v w K h hz hz' L,
    fun Q hQ p a x y => anchor_input hz hz' L Q hQ p a x y⟩

end

end Counting.AnchorBlock
