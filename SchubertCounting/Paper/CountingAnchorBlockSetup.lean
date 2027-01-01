module

public import SchubertCounting.Paper.CountingAnchorBlockVerifier
public import SchubertCounting.Paper.CountingAnchorBlockCode
public import SchubertCounting.Paper.CountingAnchorPencilCostsSpec

/-!
# The test of Theorem 6.16 on the input of a label and a basis

On the input of a balanced triple, a label `L` and a family `ω` of vectors of `ℚ^N`, the
strings written by the test are those of the pencil `A` of Lemma 6.10 over `𝔽₂` and the packed
values `λ(W_i)` of the rows `W_i` of `Q_{ω,L}`.

* `blkCost`: the packed values `λ(W_i)`, integers.
* `blkFirstCosts_read`, `blkSecondCosts_read`: the packed values written by the test.
* `blkAnswers_eq`: the input of Corollary 6.13 is the pencil of Lemma 6.10.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer FixedJoin
  VectorValuation Incidence BruhatIntervals.TypeA GaussSeries AnchorPencil AnchorColumn
  AnchorBasis

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (ω : LowerPos n → Fin (numLower n) → ℚ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "y" => pair (tripleCode u v w) (labelCode j E)
local notation "z₀" => pair (pair (tripleCode u v w) (labelCode j E)) (basisCode ω)
local notation "Y" => primeIn u v w j E 0
local notation "L" => Label.ofData j E
local notation "K" => FieldCode.K (FoldedFieldTable.code foldedBinaryTable) y
local notation "H" => blkH y
local notation "β" => basisRadix z₀ (blkGaussBound y)
local notation "Tbl" => foldedBinaryTable

/-- **The packed value** `λ(W_i)` of the `i`th Deodhar parameter, the `i`th row `W_i` of
`Q_{ω,L}`. -/
def blkCost (i : Fin d) : ℤ := blkCostAt z₀ i

include hn in
/-- The first list of Theorem 6.12 has length `ℓ(v)`. -/
theorem blkFirstCount_eq : firstCount y = g :=
  nPar_eq_paramCount u v w (tripOf_primeIn u v w (p := 0) (j := j) (E := E)) (by omega) 0

include hn in
/-- The second list of Theorem 6.12 has length `ℓ(u)`. -/
theorem blkSecondCount_eq : secondCount y = r :=
  nPar_eq_paramCount u v w (tripOf_primeIn u v w (p := 0) (j := j) (E := E)) (by omega) 1

include hn in
/-- The size bound of Theorem 6.12 is `s = M + n d`. -/
theorem blkSizeBound_eq : blkSizeBound y = M + n * d := by
  have hpos : 0 < n := by omega
  have hy := tripOf_primeIn u v w (p := 0) (j := j) (E := E)
  have h0 : nPar (primeOf y) 0 = g := nPar_eq_paramCount u v w hy hpos 0
  have h1 : nPar (primeOf y) 1 = r := nPar_eq_paramCount u v w hy hpos 1
  have hA : nAl (primeOf y) = M := nAl_of u v w hy hpos
  have hN : nOf (primeOf y) = n := nOf_of u v w hy hpos
  rw [blkSizeBound, h0, h1, hA, hN]
  rfl

include hn in
/-- The size bound `M + n d` is positive. -/
theorem blkSizeBound_pos : 0 < blkSizeBound y := by
  rw [blkSizeBound_eq u v w hn j E, card_allowedPos]
  omega

include hn in
/-- The pencil of Lemma 6.10 has size at most the size bound. -/
theorem blockSize_le_bound : blockSize u v w ≤ blkSizeBound y := by
  rw [blkSizeBound_eq u v w hn j E]
  exact blockSize_le u v w

include hn in
/-- The bound `B = s h²` of Corollary 6.13 for the size `s` of the pencil. -/
theorem blkGaussBound_eq : blkGaussBound y = blockSize u v w * H * H := by
  rw [blkGaussBound, show primeOf y = Y from rfl, blockSize_primeIn u v w hn]

/-- The input of the test splits as the triple and label, and the basis. -/
theorem pairFst_input : pairFst z₀ = y := pairFst_pair _ _

include hn hb hu hv hL

/-- The packed value of a parameter is `λ(W_i)`, for the scale `D = δ c`. -/
theorem blkCost_cast (i : Fin d) :
    (blkCost u v w j E ω i : ℚ) =
      pack (numLower n) (labelScale L ω) β (toLex ((L).values ω i)) := by
  rw [blkCost, blkCostAt, pairFst_input]
  exact packedValue_eq u v w hn hb hu hv j E hL ω _ i

/-- The packed values of a parameter fit the cost width. -/
theorem blkCost_fits (i : ℕ) : Fits (blkCostW z₀) (blkCostAt z₀ i) := by
  rw [blkCostAt, blkCostW, pairFst_input]
  exact packedValue_fits u v w hn hb hu hv j E hL ω _ le_rfl i

/-- The packed values of the first chart written by the test. -/
theorem blkFirstCosts_read (i : Fin g) :
    wordInt (blockOf (blkCostW z₀) (blkFirstCosts z₀) i.val) =
      (blkCost u v w j E ω ∘ blkVar u v w) (.inl i) := by
  have hi : i.val < firstCount (pairFst z₀) := by
    rw [pairFst_input, blkFirstCount_eq u v w hn j E]; exact i.isLt
  rw [blkFirstCosts, blockOf_flatMap (fun _ => length_word _ _) _ _ hi, Function.comp_apply,
    blkCost, blkVar, finSumFinEquiv_apply_left, Fin.val_castAdd]
  exact wordInt_word (blkCost_fits u v w hn hb hu hv j E hL ω _)

/-- The packed values of the second chart written by the test. -/
theorem blkSecondCosts_read (i : Fin r) :
    wordInt (blockOf (blkCostW z₀) (blkSecondCosts z₀) i.val) =
      (blkCost u v w j E ω ∘ blkVar u v w) (.inr i) := by
  have hi : i.val < secondCount (pairFst z₀) := by
    rw [pairFst_input, blkSecondCount_eq u v w hn j E]; exact i.isLt
  rw [blkSecondCosts, blockOf_flatMap (fun _ => length_word _ _) _ _ hi, Function.comp_apply,
    blkCost, blkVar, finSumFinEquiv_apply_right, Fin.val_natAdd, pairFst_input,
    blkFirstCount_eq u v w hn j E]
  exact wordInt_word (blkCost_fits u v w hn hb hu hv j E hL ω _)

omit hn hb hu hv hL in
/-- `(-1 : 𝔽) = 1` in the field of the binary table. -/
private theorem neg_one_field : (-1 : K) = 1 := by
  have : CharP K 2 := inferInstanceAs (CharP (GaloisField 2 _) 2)
  exact CharTwo.neg_eq 1

/-- **The input of Corollary 6.13** is the pencil of Lemma 6.10 with the exponents `λ(W_i)`. -/
theorem blkAnswers_eq :
    blkAnswers z₀ = ProbePair.probePairBlocksRawS Tbl firstCount_unary secondCount_unary
      blkSizeBound_unary y
      (productAffineCode (Tbl).code (z := y) (blockCoeffs u v w K (anchorObs ζ L)))
      (blkFirstCosts z₀) (blkSecondCosts z₀) (blockSize u v w) (blkCostW z₀) := by
  rw [blkAnswers, pairFst_input, show primeOf y = Y from rfl,
    blockPencilCode_eq u v w hn hb hu hv j E hL _ _ (neg_one_field u v w j E),
    blockSize_primeIn u v w hn]

end

end Counting.AnchorBlock
