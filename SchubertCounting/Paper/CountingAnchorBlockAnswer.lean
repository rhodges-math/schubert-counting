module

public import SchubertCounting.Paper.CountingAnchorBlockSetup
public import SchubertCounting.Paper.CountingAnchorVecOrder
public import SchubertCounting.Paper.CountingAnchorPencilCompare

/-!
# The answers of Corollary 6.13 in the test of Theorem 6.16

For the pencil `A` of Lemma 6.10, Corollary 6.13, applied with the exponents `λ(W_i)` of the
rows `W_i = ν(q_i)` of `Q_{ω,L}`, returns whether `A(qZ)` is invertible and, for every pair of
block indices, the packed minimum entry valuation of that block of `A(qZ)⁻¹`. The test reads the
block in row `g_p` (the holder of the final value at `p`) and column `g_a = T_a`; its minimum
entry valuation is `γ_{p,a} = min_{b,c} ν([ρ_p A(qZ)⁻¹ σ_a]_{bc})`, and the packed comparisons of
the test at `(p, a)` are the comparisons `γ_{p,a} + ω_a ≥ ω_p` and `γ_{p,a} + ω_a = ω_p`.

* `blkAnswers_full`: the first bit says whether `A(qZ)` is invertible.
* `blkHolder_eq`: the holder read by the test is that of the update system.
* `blkAnswer_iff`: the packed comparisons at `(p, a)`.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer FixedJoin
  VectorValuation Incidence BruhatIntervals.TypeA GaussSeries AnchorPencil AnchorColumn
  AnchorBasis OpTransfer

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
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "y" => pair (tripleCode u v w) (labelCode j E)
local notation "z₀" => pair (pair (tripleCode u v w) (labelCode j E)) (basisCode ω)
local notation "Y" => primeIn u v w j E 0
local notation "L" => Label.ofData j E
local notation "K" => FieldCode.K (FoldedFieldTable.code foldedBinaryTable) y
local notation "H" => blkH y
local notation "β" => basisRadix z₀ (blkGaussBound y)
local notation "Tbl" => foldedBinaryTable
local notation "Sch" => schedule α α′ ζ
local notation "Ix" => ((Fin (blockSize u v w) × Fin H) × Fin H)
local notation "Wv" => fun i => toLex (Label.values (Label.ofData j E) ω i)
local notation "Tm" => 2 * ((blockSize u v w * H * H : ℕ) : ℤ) * basisBound z₀
local notation "Lx" => Lex (Fin (numLower n) → ℚ)

include hn

/-- The radix is `β = 2T + 1`. -/
theorem blkRadix_eq : β = 2 * Tm + 1 := by
  rw [basisRadix, blkGaussBound_eq u v w hn j E]

include hb hu hv hL in
/-- The digits of `λ(W_i)` lie in `[-R, R]` with `R = 2^B`. -/
theorem intDigits_blkCost (l : Fin g ⊕ Fin r) :
    IntDigits (labelScale L ω) (basisBound z₀)
      (ofLex (toLex ((L).values ω (blkVar u v w l)))) :=
  intDigits_values_basis u v w hn hb hu hv j E hL ω _

include hb hu hv hL

/-- **Corollary 6.13 for the pencil of Lemma 6.10**: the first bit of its answers says whether
`A(qZ)` is invertible. -/
theorem blkAnswers_full :
    (blkAnswers z₀)[0]?.getD false = true ↔
      IsUnit (qSquare K H (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L))) := by
  have h := (VectorBlocks.blocksOrder_of_eq foldedBinaryTable firstCount_unary secondCount_unary
    blkSizeBound_unary y (foldedBinaryTable_valid y) (blkFirstCount_eq u v w hn j E)
    (blkSecondCount_eq u v w hn j E) (blkSizeBound_pos u v w hn j E)
    (blockSize_le_bound u v w hn j E) (blkH_pos y) (dvd_refl _)
    (blockCoeffs u v w K (anchorObs ζ L)) (blkCostW z₀) (blkFirstCosts z₀) (blkSecondCosts z₀)
    (blkVar u v w) (scale_pos u v w j E hL ω) (by unfold basisBound; positivity)
    (blkRadix_eq u v w hn j E ω) Wv (intDigits_blkCost u v w hn hb hu hv j E hL ω)
    (blkCost u v w j E ω) (blkCost_cast u v w hn hb hu hv j E hL ω)
    (fun i => (blkFirstCosts_read u v w hn hb hu hv j E hL ω i).trans (Function.comp_apply ..))
    (fun i => (blkSecondCosts_read u v w hn hb hu hv j E hL ω i).trans
      (Function.comp_apply ..))).1
  rw [← blkAnswers_eq u v w hn hb hu hv j E hL ω] at h
  exact h

omit hb hu hv hL in
/-- **The holder read by the test** at `p` is that of the update system: one more than the
index of the unknown holding the final value at `p`, or zero. -/
theorem blkHolder_eq (p : LowerPos n) :
    blkHolder z₀ (posIdx n p) = UpdSystem.holderNumber
      ((updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
        ((lowerNumber n).symm p)) := by
  have hy : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
  rw [blkHolder, pairFst_input, show primeOf y = Y from rfl,
    changeCount_eq_schedule_length u v w hy (by omega)]
  exact holder_eq_ver u v w hy (by omega) p le_rfl

/-- **The packed comparisons at `(p, a)`** are the comparisons of the minimum entry valuation
`γ_{p,a} = min_{b,c} ν([ρ_p A(qZ)⁻¹ σ_a]_{bc})` plus `ω_a` with `ω_p`. -/
theorem blkAnswer_iff (Q : (Matrix Ix Ix (CoeffField u v w K H))ˣ)
    (hQ : Q.val = qSquare K H (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)))
    (p : LowerPos n) (f : AllowedPos ζ) :
    (BlkAtLeast z₀ ((allowedNumber ζ).symm f).val (posIdx n p) ↔
      ((toLex (ω p) : Lx) : WithTop Lx) ≤
        qBlockMin u v w K Wv (Q⁻¹).val p f + ↑(toLex (ω (anchorRows ζ L f)) : Lx)) ∧
    (BlkAttained z₀ ((allowedNumber ζ).symm f).val (posIdx n p) ↔
      qBlockMin u v w K Wv (Q⁻¹).val p f + ↑(toLex (ω (anchorRows ζ L f)) : Lx) =
        ((toLex (ω p) : Lx) : WithTop Lx)) := by
  set a := (allowedNumber ζ).symm f with ha_def
  have hanc : ancPos (primeOf y) a.val = posIdx n (anchorRows ζ L f) :=
    ancPos_of j E 0 hn hb hu hv hL f
  have hV : packedWidth z₀ (blkGaussBound y) ≤ blkCostW z₀ := by rw [blkCostW, pairFst_input]
  have hP := packedCoord_fits u v w hn j E ω (blkGaussBound y) hV p
  have hQf := packedCoord_fits u v w hn j E ω (blkGaussBound y) hV (anchorRows ζ L f)
  have ht : blkTargetAt z₀ a.val (posIdx n p) = packedCoord z₀ (blkGaussBound y) (posIdx n p) -
      packedCoord z₀ (blkGaussBound y) (posIdx n (anchorRows ζ L f)) := by
    rw [blkTargetAt, pairFst_input, hanc]
  have hlen : ((blkEntryAt z₀ a.val (posIdx n p)).drop 2).length = blkOrderWidth z₀ := by
    simp [blkEntryAt, ScalarBlocks.blockAnswer, length_blockOf]
  have hd' : Fits (blkOrderWidth z₀ + 1) (blkOrderAt z₀ a.val (posIdx n p)) := by
    have h := productDetCost_fits_extra ((blkEntryAt z₀ a.val (posIdx n p)).drop 2)
    rw [hlen] at h
    exact h
  have hfitX : Fits (blkCmpW z₀) (blkOrderAt z₀ a.val (posIdx n p) -
      blkTargetAt z₀ a.val (posIdx n p)) := by
    rw [ht]
    unfold Fits at hd' hP hQf ⊢
    set U := blkOrderWidth z₀
    set V := blkCostW z₀
    have h1 : (2 : ℤ) ^ (U + 1 - 1) ≤ 2 ^ (U + V) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℤ) ^ (V - 1) ≤ 2 ^ (U + V) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℤ) ^ (blkCmpW z₀ - 1) = 4 * 2 ^ (U + V) := by
      rw [show blkCmpW z₀ - 1 = (U + V) + 2 by unfold blkCmpW; omega, pow_add]
      ring
    rw [h3]
    rw [abs_lt] at hd' hP hQf ⊢
    constructor <;> linarith [hd'.1, hd'.2, hP.1, hP.2, hQf.1, hQf.2]
  have hD : (0 : ℤ) < labelScale L ω := scale_pos u v w j E hL ω
  have hR : (0 : ℤ) ≤ basisBound z₀ := by unfold basisBound; positivity
  have hβ := blkRadix_eq u v w hn j E ω
  have hT : (0 : ℤ) ≤ Tm :=
    mul_nonneg (mul_nonneg zero_le_two (Int.natCast_nonneg _)) hR
  have hH : 0 < H := blkH_pos y
  have hsize : 1 ≤ blockSize u v w * H * H := by
    have : 0 < blockSize u v w := by
      have hM : 0 < M := by rw [card_allowedPos]; omega
      unfold blockSize
      omega
    exact Nat.mul_pos (Nat.mul_pos this hH) hH
  have hRT : basisBound z₀ + basisBound z₀ ≤ Tm := by
    have h2 : (1 : ℤ) ≤ ((blockSize u v w * H * H : ℕ) : ℤ) := by exact_mod_cast hsize
    calc basisBound z₀ + basisBound z₀ = 2 * 1 * basisBound z₀ := by ring
      _ ≤ Tm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) hR
  have hω : IntDigits (labelScale L ω) Tm (ω p - ω (anchorRows ζ L f)) :=
    ((intDigits_coord_basis u v w hn hb hu hv j E hL ω p).sub
      (intDigits_coord_basis u v w hn hb hu hv j E hL ω _)).mono hRT
  have hpk : (blkTargetAt z₀ a.val (posIdx n p) : ℚ) =
      pack (numLower n) (labelScale L ω) β (toLex (ω p)) -
        pack (numLower n) (labelScale L ω) β (toLex (ω (anchorRows ζ L f))) := by
    rw [ht, Int.cast_sub, packedCoord_eq u v w hn hb hu hv j E hL ω,
      packedCoord_eq u v w hn hb hu hv j E hL ω]
  have hhold := blkHolder_eq u v w hn j E ω p
  cases hver : (updateSystem Sch (fun i => (allowedNumber ζ i).val)).ver (Sch).length
      ((lowerNumber n).symm p) with
  | none =>
    rw [hver] at hhold
    have hnf : ¬ BlkFiniteAt z₀ a.val (posIdx n p) := fun h => h.1 hhold
    rw [qBlockMin_eq_top u v w K Wv (Q⁻¹).val p f hver, WithTop.top_add]
    exact ⟨⟨fun _ => le_top, fun _ h => absurd h hnf⟩,
      ⟨fun h => absurd h.1 hnf, fun h => absurd h WithTop.top_ne_coe⟩⟩
  | some yv =>
    rw [hver] at hhold
    set i := (rowIdx u v w).symm yv
    have hrow : blkHolder z₀ (posIdx n p) - 1 = i.val := by
      have hc := columnNumber_rowIdx u v w i
      rw [Equiv.apply_symm_apply] at hc
      rw [hhold, UpdSystem.holderNumber, hc, Nat.add_sub_cancel]
    have hcol : changeCount (primeOf (pairFst z₀)) + a.val = (anchorUnknownIdx u v w f).val := by
      have hy : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
      rw [pairFst_input, show primeOf y = Y from rfl,
        changeCount_eq_schedule_length u v w hy (by omega)]
      exact ((rowIdx_eq_initial_iff u v w _ a).1 (by simp [anchorUnknownIdx, a])).symm
    have hs : pencilSize (primeOf (pairFst z₀)) = blockSize u v w := by
      rw [pairFst_input]
      exact blockSize_primeIn u v w hn j E
    have hU : blkOrderWidth z₀ = ProbePair.probePairWidth foldedBinaryTable firstCount_unary
        blkSizeBound_unary y (blkCostW z₀) := by
      rw [blkOrderWidth, pairFst_input]
    have hent : blkEntryAt z₀ a.val (posIdx n p) = ScalarBlocks.blockAnswer
        (ProbePair.probePairWidth foldedBinaryTable firstCount_unary blkSizeBound_unary y
          (blkCostW z₀))
        (blockSize u v w) (ProbePair.probePairBlocksRawS foldedBinaryTable firstCount_unary
          secondCount_unary blkSizeBound_unary y
          (productAffineCode (foldedBinaryTable).code (z := y)
            (blockCoeffs u v w K (anchorObs ζ L)))
          (blkFirstCosts z₀) (blkSecondCosts z₀) (blockSize u v w) (blkCostW z₀))
        i.val (anchorUnknownIdx u v w f).val := by
      rw [blkEntryAt, hrow, hcol, hs, ← blkAnswers_eq u v w hn hb hu hv j E hL ω, ← hU]
    obtain ⟨hmap, hdig⟩ := (VectorBlocks.blocksOrder_of_eq foldedBinaryTable firstCount_unary
      secondCount_unary blkSizeBound_unary y (foldedBinaryTable_valid y)
      (blkFirstCount_eq u v w hn j E) (blkSecondCount_eq u v w hn j E)
      (blkSizeBound_pos u v w hn j E) (blockSize_le_bound u v w hn j E) (blkH_pos y)
      (dvd_refl _) (blockCoeffs u v w K (anchorObs ζ L)) (blkCostW z₀) (blkFirstCosts z₀)
      (blkSecondCosts z₀) (blkVar u v w) hD hR hβ Wv
      (intDigits_blkCost u v w hn hb hu hv j E hL ω) (blkCost u v w j E ω)
      (blkCost_cast u v w hn hb hu hv j E hL ω)
      (fun i => (blkFirstCosts_read u v w hn hb hu hv j E hL ω i).trans (Function.comp_apply ..))
      (fun i => (blkSecondCosts_read u v w hn hb hu hv j E hL ω i).trans
        (Function.comp_apply ..))).2 Q hQ i (anchorUnknownIdx u v w f)
    rw [← hent] at hmap
    rw [← qBlockMin_eq_single u v w K Wv (Q⁻¹).val p f yv hver] at hmap hdig
    obtain ⟨hdec, hpack⟩ := VectorBlocks.answer_unpack hD hT hβ hmap hdig
    rw [← hdec]
    have hfin : BlkFiniteAt z₀ a.val (posIdx n p) ↔
        VectorBlocks.answerOrder (blkEntryAt z₀ a.val (posIdx n p)) ≠ ⊤ := by
      unfold BlkFiniteAt VectorBlocks.answerOrder
      rw [hhold]
      split_ifs with hfl <;> simp [hfl, UpdSystem.holderNumber]
    have hord : ∀ d : ℤ, VectorBlocks.answerOrder (blkEntryAt z₀ a.val (posIdx n p)) = d →
        blkOrderAt z₀ a.val (posIdx n p) = d := by
      intro d hd
      unfold VectorBlocks.answerOrder at hd
      split_ifs at hd with hfl
      · exact WithTop.coe_injective hd
      · exact absurd hd WithTop.top_ne_coe
    refine ⟨(le_iff_answer _ _ hfin _ _ hord (fun _ => hfitX) _ _ _ fun d hd => ?_).symm,
      (eq_iff_answer _ _ hfin _ _ hord (fun _ => hfitX) _ _ _ fun d hd => ?_).symm⟩
    · exact le_add_iff_packed hD hT hβ (hpack d hd).1 hω (hpack d hd).2 hpk
    · exact add_eq_iff_packed hD hT hβ (hpack d hd).1 hω (hpack d hd).2 hpk

end

end Counting.AnchorBlock
