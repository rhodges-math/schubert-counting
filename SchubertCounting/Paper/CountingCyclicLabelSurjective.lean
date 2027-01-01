module

public import SchubertCounting.Paper.CountingCyclicLabelRotation
public import SchubertCounting.Paper.CountingCyclicInverseFlags

/-! # Surjectivity of label rotation and the comparison of its fiber weights -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} {u v w : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}

local notation "a" => (Fin.revPerm * u)
local notation "aRight" => (Fin.revPerm * v)
local notation "z" => (Fin.revPerm * w)
local notation "ar" => (Fin.revPerm * v)
local notation "br" => (Fin.revPerm * (Fin.revPerm * w))
local notation "zr" => (Fin.revPerm * (Fin.revPerm * u))
local notation "Src" => CyclicLabels u v w ω
local notation "Dst" => CyclicLabels v (Fin.revPerm * w) (Fin.revPerm * u) (rotPosVal ω)
local notation "K" => IterPuiseux b

/-- The rotated flag pair depends only on the flag of the first representative. -/
theorem rotatedFlagPair_congr_first {g U F F' : Matrix (Fin n) (Fin n) K}
    (h : ∃ C, InUpperBorel C ∧ F' = F * C) :
    SameFlagPair (rotatedFlagPair g U F) (rotatedFlagPair g U F') := by
  obtain ⟨C, hC, hEq⟩ := h
  exact ⟨⟨C, hC, by simp only [rotatedFlagPair, hEq, Matrix.mul_assoc]⟩,
    ⟨C, hC, by simp only [rotatedFlagPair, hEq, Matrix.mul_assoc]⟩⟩

variable (hbal : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)

/-- Every consistent label at the rotated target has a predecessor. This
includes the case of failed Bruhat comparisons using the empty-set convention. -/
theorem rotateLabel_surjective : Function.Surjective (rotateLabel hbal hω hm) := by
  intro L'
  let g := valuedTarget ω
  have hg : IsValuedTarget ω g := isValuedTarget_valuedTarget ω
  have hMonge := isMongeTarget_of_valued hg hm
  obtain ⟨U, τ, V, hFac⟩ := exists_thirdFlag_factor g (bottomLeftMinor_ne_zero_pert hMonge)
  have hBalR := length_balanced_rotated u v w hbal
  have hωR := rotPosVal_linearIndependent hω
  have hMongeR := rotPosVal_strictMonge hm
  have hgR := rotatedTarget_valued hg hm hFac
  have hCenterR := isMongeTarget_of_valued hgR hMongeR
  obtain ⟨U', τ', V', hFac'⟩ :=
      exists_thirdFlag_factor (rotatedTarget g U) (bottomLeftMinor_ne_zero_pert hCenterR)
  obtain ⟨r, hr, hrVal⟩ := exists_chartSolution_carryingLabel hBalR hωR hMongeR L' hgR
  have hrPair := isPairSolution_of_chartSolution (bruhatLE_rev_mul_iff.mpr L'.property.1)
    (bruhatLE_rev_mul_iff.mpr L'.property.2.1) hr
  obtain ⟨F, G, hPair, hRep⟩ := exists_unrotated_isPairSolution hg.1
    (fun i => (hg.2 (LowerPos.mk i i le_rfl)).1) hFac hFac' hrPair
  have ha := bruhatLE_of_inRichardson hPair.1
  have hb := bruhatLE_of_inRichardson hPair.2.1
  have hu := bruhatLE_rev_mul_iff.mp ha
  have hv := bruhatLE_rev_mul_iff.mp hb
  have hCover := (pairCount_of_valuedTarget u v w hbal hg hω hu hv).2
  obtain ⟨x, y, hx, hy, hCovered⟩ := hCover F G hPair
  obtain ⟨q, hq, hqRep⟩ := exists_chartSolution_of_flagPair ha hb hPair hx hy hCovered
  obtain ⟨L, ⟨hMem, hVal⟩, -⟩ := chartSolution_unique_label_of_target
    u v w hbal hg hω hm ha hb hq
  let L₀ : Src := ⟨L, hu, hv, hMem⟩
  let W : LabelRotationStep L₀ L' :=
    ⟨g, U, τ, V, q, r, hg, hFac, hq, hVal, hr, hrVal,
      hRep.symm.trans (rotatedFlagPair_congr_first hqRep.1)⟩
  exact ⟨L₀, rotateLabel_eq_of_step hbal hω hm W⟩

/-- Rotation injects a label fiber into its rotated fiber. Hence it cannot lower
the determinant weight. -/
theorem rotateLabel_weight_le (L : Src) : L.val.weight ≤ (rotateLabel hbal hω hm L).val.weight := by
  let L' := rotateLabel hbal hω hm L
  obtain ⟨W⟩ : Nonempty (LabelRotationStep L L') := rotateLabel_step hbal hω hm L
  let S := {q : Fin (numParams a aRight z) → K // ChartSolution a aRight z W.target q ∧
    ∀ i, valVec b (q i) = L.val.values ω i}
  let S' :=
    {r : Fin (numParams ar br zr) → K // ChartSolution ar br zr (rotatedTarget W.target W.left) r ∧
    ∀ i, valVec b (r i) = L'.val.values (rotPosVal ω) i}
  have ha := bruhatLE_rev_mul_iff.mpr L.property.1
  have hb := bruhatLE_rev_mul_iff.mpr L.property.2.1
  have haR := bruhatLE_rev_mul_iff.mpr L'.property.1
  have hbR := bruhatLE_rev_mul_iff.mpr L'.property.2.1
  obtain ⟨hLabel, hCons⟩ := (mem_consistentLabels a aRight z ω).mp L.property.2.2
  have hExists (q : S) : ∃ r : S', SameFlagPair (chartFlagPair ar br zr r.val)
      (rotatedFlagPair W.target W.left (chartFlagPair a aRight z q.val).1) := by
    obtain ⟨r, hr, hRep⟩ := exists_rotated_chartSolution u v w hbal L.property.1 L.property.2.1
      W.valuedTarget hω hm W.factors q.property.1
    have hVals := rotatedChart_values_eq_of_label hLabel hCons hω
      (card_allowedPos_add_numParams u v w hbal ha hb) ha hb haR hbR
      W.valuedTarget W.valuedTarget q.property.1 W.sourceSolution q.property.2 W.sourceValues
      W.factors W.factors hr.1 W.rotatedSolution.1 hRep W.flags
    exact ⟨⟨r, hr, fun i => (hVals i).trans (W.rotatedValues i)⟩, hRep⟩
  choose f hf using hExists
  have hInj : Function.Injective f := by
    intro q q' he
    have hSame := hf q
    rw [he] at hSame
    have hBack := sameFlagPair_of_rotated W.valuedTarget.1
      (fun i => (W.valuedTarget.2 (LowerPos.mk i i le_rfl)).1)
      (isPairSolution_of_chartSolution ha hb q.property.1)
      (isPairSolution_of_chartSolution ha hb q'.property.1)
      (hSame.symm.trans (hf q'))
    exact Subtype.ext (chartFlagPair_params_eq ha hb q.property.1.1 q'.property.1.1 hBack)
  have hCard : Nat.card S = L.val.weight :=
    valuedTarget_card_lexLabel u v w hbal L.property.1 L.property.2.1 W.valuedTarget hω hm
        L.property.2.2
  have hCard' : Nat.card S' = L'.val.weight :=
    valuedTarget_card_lexLabel v (Fin.revPerm * w) (Fin.revPerm * u)
      (length_balanced_rotated u v w hbal) L'.property.1 L'.property.2.1
      (rotatedTarget_valued W.valuedTarget hm W.factors)
      (rotPosVal_linearIndependent hω) (rotPosVal_strictMonge hm) L'.property.2.2
  let _ : Finite S' := Nat.finite_of_card_ne_zero (by
    rw [hCard']
    exact Int.natAbs_ne_zero.mpr ((mem_consistentLabels ar br zr _).mp L'.property.2.2).1.det_ne)
  change L.val.weight ≤ L'.val.weight
  rw [← hCard, ← hCard']
  exact Nat.card_le_card_of_injective f hInj

end Counting
