module

public import SchubertCounting.Paper.CountingAnchorPencilVerifier
public import SchubertCounting.Paper.CountingAnchorBasisPack
public import SchubertCounting.Paper.CountingVectorBlocksCorollary

/-!
# The test of Theorem 6.16

On the input `z = ⟨y, b⟩` of a triple and a label (`y`) and of a strictly Monge basis `ω` with
rational coordinates in binary (`b`), the test

* computes the matrix size `h` of Corollary 6.13 for `K = 𝔽₂`, the list lengths `ℓ(v)`, `ℓ(u)`
  and the size bound `s = M + n d` (`blkH`, the size `h_0 = h_X h_Y` of Theorem 6.12);
* writes the pencil `A` of Lemma 6.10 over `𝔽₂`;
* computes `Q_{ω,L}` by exact rational elimination and writes the exponents `λ(W_i)` of its rows
  `W_i = ν(q_i)`, as in the proof of Corollary 6.13;
* applies Corollary 6.13 to `A` (`blkAnswers`): its first bit says whether `A(qZ)` is
  invertible, and its answer for the block in row `g_p` and column `g_a = T_a` is the packed
  minimum entry valuation of that block of `A(qZ)⁻¹`, which is `(P P_𝒜⁻¹)_{p,a}` by (6.11);
* at every nonanchor position `p`, accepts when (5.37) holds, comparing these packed values with
  `λ(ω_p) - λ(ω_a)` (`BlockTestAccepts`).
-/

@[expose] public section

namespace Counting.AnchorBlock

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer FixedJoin
  AnchorPencil AnchorBasis

noncomputable section

/-- The size bound `s = M + n d` handed to Theorem 6.12, read from the triple and label `y`. -/
def blkSizeBound (y : List Bool) : ℕ :=
  nAl (primeOf y) + nOf (primeOf y) * (nPar (primeOf y) 0 + nPar (primeOf y) 1)

/-- The size bound `M + n d` is a unary function. -/
theorem blkSizeBound_unary : UnaryFn blkSizeBound :=
  (alRk_ufam.at primeOf_mem_FP (numLower_unary (nOf_unary primeOf_mem_FP))).add
    ((nOf_unary primeOf_mem_FP).mul ((nPar_unary primeOf_mem_FP).add
      (nPar_unary primeOf_mem_FP)))

local notation "Tbl" => foldedBinaryTable
local notation "hG" => firstCount_unary
local notation "hR" => secondCount_unary
local notation "hN" => blkSizeBound_unary

/-- **The matrix size** `h` of Corollary 6.13 for `𝔽₂`, `ℓ(v)`, `ℓ(u)` and `s = M + n d`. -/
def blkH (y : List Bool) : ℕ := VectorBlocks.vbH Tbl hG hR hN y

/-- The matrix size is positive. -/
theorem blkH_pos (y : List Bool) : 0 < blkH y :=
  (VectorBlocks.vbH_computable Tbl hG hR hN).2 y

/-- The bound `B = s h²` on the degrees in Corollary 6.13, for the size `s` of the pencil. -/
def blkGaussBound (y : List Bool) : ℕ := pencilSize (primeOf y) * blkH y * blkH y

/-- The word width of the packed values. -/
def blkCostW (z : List Bool) : ℕ := packedWidth z (blkGaussBound (pairFst z))

/-- The packed value `λ(W_i)` of the `i`th parameter. -/
def blkCostAt (z : List Bool) (i : ℕ) : ℤ := packedValue z (blkGaussBound (pairFst z)) i

/-- The packed values `λ(W_i)` of the first chart. -/
def blkFirstCosts (z : List Bool) : List Bool :=
  (List.range (firstCount (pairFst z))).flatMap fun i => word (blkCostW z) (blkCostAt z i)

/-- The packed values `λ(W_i)` of the second chart. -/
def blkSecondCosts (z : List Bool) : List Bool :=
  (List.range (secondCount (pairFst z))).flatMap fun i =>
    word (blkCostW z) (blkCostAt z (firstCount (pairFst z) + i))

/-- **Corollary 6.13 applied to the pencil of Lemma 6.10** with the exponents `λ(W_i)`: the
answers of Theorem 6.12 for all blocks, at the matrix size `h` of Corollary 6.13. -/
def blkAnswers (z : List Bool) : List Bool :=
  ProbePair.probePairBlocksRawS Tbl hG hR hN (pairFst z)
    (pencilCode (Tbl).code (pairFst z) (primeOf (pairFst z))) (blkFirstCosts z)
    (blkSecondCosts z) (pencilSize (primeOf (pairFst z))) (blkCostW z)

/-- The word width of the returned orders. -/
def blkOrderWidth (z : List Bool) : ℕ :=
  ProbePair.probePairWidth Tbl hG hN (pairFst z) (blkCostW z)

/-- The holder of the final value at the lower position `p`: one more than the index of the
unknown `g_p`, or zero if `p` never holds an unknown. -/
def blkHolder (z : List Bool) (p : ℕ) : ℕ :=
  holder (primeOf (pairFst z)) (changeCount (primeOf (pairFst z))) p

/-- The returned entry for the block in row `g_p` and column `g_a = T_a`. -/
def blkEntryAt (z : List Bool) (a p : ℕ) : List Bool :=
  ScalarBlocks.blockAnswer (blkOrderWidth z) (pencilSize (primeOf (pairFst z))) (blkAnswers z)
    (blkHolder z p - 1) (changeCount (primeOf (pairFst z)) + a)

/-- The returned order is finite. -/
def BlkFiniteAt (z : List Bool) (a p : ℕ) : Prop :=
  blkHolder z p ≠ 0 ∧ (blkEntryAt z a p)[1]?.getD false = true

/-- The returned finite order. -/
def blkOrderAt (z : List Bool) (a p : ℕ) : ℤ := wordInt ((blkEntryAt z a p).drop 2)

/-- The word width of the comparisons. -/
def blkCmpW (z : List Bool) : ℕ := blkOrderWidth z + blkCostW z + 3

/-- The packed difference `λ(ω_p) - λ(ω_a)` for the `a`th anchor. -/
def blkTargetAt (z : List Bool) (a p : ℕ) : ℤ :=
  packedCoord z (blkGaussBound (pairFst z)) p -
    packedCoord z (blkGaussBound (pairFst z)) (ancPos (primeOf (pairFst z)) a)

/-- `min_{b,c} ν([A(qZ)⁻¹_{g_p, g_a}]_{bc}) + ω_a ≥ ω_p`, on the packed values. -/
def BlkAtLeast (z : List Bool) (a p : ℕ) : Prop :=
  BlkFiniteAt z a p → ¬ Ellipsoid.negW (blkCmpW z) (blkOrderAt z a p - blkTargetAt z a p)

/-- `min_{b,c} ν([A(qZ)⁻¹_{g_p, g_a}]_{bc}) + ω_a = ω_p`, on the packed values. -/
def BlkAttained (z : List Bool) (a p : ℕ) : Prop :=
  BlkFiniteAt z a p ∧
    ¬ Ellipsoid.negW (blkCmpW z) (blkOrderAt z a p - blkTargetAt z a p) ∧
    ¬ Ellipsoid.negW (blkCmpW z) (blkTargetAt z a p - blkOrderAt z a p)

/-- **The test of Theorem 6.16**: `A(qZ)` is invertible, and (5.37) holds at every nonanchor
position `p`. -/
def BlockTestAccepts (z : List Bool) : Prop :=
  (blkAnswers z)[0]?.getD false = true ∧
    ∀ p < numLower (nOf (primeOf (pairFst z))), ¬ IsAnchorNumber (pairFst z) p →
      (∀ a < nAl (primeOf (pairFst z)), BlkAtLeast z a p) ∧
        ∃ a < nAl (primeOf (pairFst z)), BlkAttained z a p

end

end Counting.AnchorBlock
