module

public import SchubertCounting.Paper.CountingAnchorBlockDecode
public import SchubertCounting.Paper.CountingVectorBlocks

/-!
# The blocks read in the proof of Theorem 6.16

For the pencil `A` of Lemma 6.10, the column `σ_a` is the coordinate column of the unknown
`g_a = T_a` prescribed at the anchor `a`, and the row `ρ_p` is the coordinate row of the final
unknown `g_p` at `p` (zero if `p` never holds an unknown). Hence `ρ_p A⁻¹ σ_a` is the block of
`A⁻¹` in row `g_p` and column `g_a`, and the answer of Corollary 6.13 for `(p, a)` is the decoded
minimum entry valuation of that block of `A(qZ)⁻¹`, which is `(P P_𝒜⁻¹)_{p,a}` by (6.11).

* `blockColumn_eq_single`, `blockRow_eq_single`, `blockRow_eq_zero`: `σ_a` and `ρ_p` as
  coordinate vectors.
* `blockOrder_eq_blockMin`: `ord_π(ρ_p A(π^a Z)⁻¹ σ_a)` is the minimum entry order of a block.
* `decode_blockOrder_blocks`: its decoding is the minimum valuation of the block of `A(qZ)⁻¹`
  given by Corollary 6.13.
-/

@[expose] public section

namespace Counting.AnchorBlock

open CentralMultivar GaussSeries Incidence Matrix SkewFields VectorValuation OrderPrice
  BruhatIntervals.TypeA AnchorColumn ScalarBlocks VectorBlocks

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "Sch" => schedule α α′ ζ
local notation "Lbl" => Label n d

/-- The index `g_a = T_a` of the unknown prescribed at the anchor `a`. -/
def anchorUnknownIdx (a : AllowedPos ζ) : Fin (blockSize u v w) :=
  (rowIdx u v w).symm (.inr (.inl ((allowedNumber ζ).symm a)))

/-- **The column `σ_a` is the coordinate column** of the unknown `g_a`. -/
theorem blockColumn_eq_single (a : AllowedPos ζ) :
    blockColumn u v w K a = Pi.single (anchorUnknownIdx u v w a) 1 := by
  funext j
  by_cases hj : j = anchorUnknownIdx u v w a
  · subst hj
    simp [blockColumn, anchorColumn, anchorUnknownIdx]
  · have hj' : rowIdx u v w j ≠ .inr (.inl ((allowedNumber ζ).symm a)) := fun he =>
      hj ((Equiv.eq_symm_apply _).mpr he)
    simp [blockColumn, anchorColumn, hj, hj']

/-- **The row `ρ_p` is the coordinate row** of the final unknown `g_p` at `p`. -/
theorem blockRow_eq_single (p : LowerPos n) (y : RowSquareIndex α α′ ζ)
    (hy : (updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
      ((lowerNumber n).symm p) = some y) :
    blockRow u v w K p = Pi.single ((rowIdx u v w).symm y) 1 := by
  funext i
  by_cases hi : i = (rowIdx u v w).symm y
  · subst hi
    simp [blockRow, anchorRow, hy]
  · have hi' : rowIdx u v w i ≠ y := fun he => hi ((Equiv.eq_symm_apply _).mpr he)
    simp [blockRow, anchorRow, hy, hi, Ne.symm hi']

/-- The row `ρ_p` is zero if `p` never holds an unknown. -/
theorem blockRow_eq_zero (p : LowerPos n)
    (hy : (updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
      ((lowerNumber n).symm p) = none) :
    blockRow u v w K p = 0 := by
  funext i
  simp [blockRow, anchorRow, hy]

variable {u v w K} {h : ℕ}

local notation "TF" => TensorGenField K (Fin g) (Fin r) h h
local notation "Ix" => ((Fin (blockSize u v w) × Fin h) × Fin h)

/-- **`ord_π(ρ_p A(π^a Z)⁻¹ σ_a)` is the minimum entry order of the block** of `A(π^a Z)⁻¹` in
row `g_p` and column `g_a`. -/
theorem blockOrder_eq_blockMin (A : (Matrix Ix Ix (Laur TF))ˣ) (p : LowerPos n)
    (a : AllowedPos ζ) (y : RowSquareIndex α α′ ζ)
    (hy : (updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
      ((lowerNumber n).symm p) = some y) :
    blockOrder A p a =
      blockMinOrder (A⁻¹).val ((rowIdx u v w).symm y) (anchorUnknownIdx u v w a) := by
  unfold blockOrder
  rw [blockRow_eq_single u v w K p y hy, blockColumn_eq_single, comp_single, comp_single,
    scalarTensorOutput_single]
  rfl

/-- **The decoded answer for `(p, a)` is the minimum valuation of a block** of `A(qZ)⁻¹`: for
`p` holding the final unknown `g_p`, decoding `ord_π(ρ_p A(π^a Z)⁻¹ σ_a)` gives the minimum
entry valuation of the block of `A(qZ)⁻¹` in row `g_p` and column `g_a`, as computed by
Corollary 6.13. -/
theorem decode_blockOrder_blocks (L : Lbl) {N : ℕ} (W : Fin d → Lex (Fin N → ℚ)) {D R β : ℤ}
    (hD : 0 < D) (hR : 0 ≤ R) (hβ : β = 2 * (2 * (blockSize u v w * h * h : ℕ) * R) + 1)
    (hW : ∀ l, IntDigits D R (ofLex (W (blkVar u v w l)))) (cost : Fin d → ℤ)
    (hcost : ∀ x, (cost x : ℚ) = pack N D β (W x)) (A : (Matrix Ix Ix (Laur TF))ˣ)
    (hA : A.val = FixedJoin.scalarOrdinarySquare (blockCoeffs u v w K (anchorObs ζ L))
      (cost ∘ blkVar u v w) h h) (Q : (Matrix Ix Ix (Frac TF (Fin d)))ˣ)
    (hQ : Q.val = qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)))
    (p : LowerPos n) (a : AllowedPos ζ) (y : RowSquareIndex α α′ ζ)
    (hy : (updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
      ((lowerNumber n).symm p) = some y) :
    blkDecode N D β (2 * (blockSize u v w * h * h : ℕ) * R) (blockOrder A p a) =
      blockMinValue W (Q⁻¹).val ((rowIdx u v w).symm y) (anchorUnknownIdx u v w a) := by
  rw [blkDecode, blockOrder_eq_blockMin A p a y hy]
  exact decode_vectorBlock _ hD hR hβ W hW cost hcost A hA Q hQ _ _

end

end Counting.AnchorBlock
