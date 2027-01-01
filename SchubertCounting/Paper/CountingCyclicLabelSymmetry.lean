module

public import SchubertCounting.Paper.CountingCyclicLabelSurjective
public import SchubertCounting.Paper.CountingCyclicCycleClosure
public import SchubertCounting.Paper.CountingCyclicCubeFlags

/-! # Cyclic symmetry of the consistent labels -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} {u v w : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}

local notation "Src" => CyclicLabels u v w ω
local notation "Dst" => CyclicLabels v (Fin.revPerm * w) (Fin.revPerm * u) (rotPosVal ω)

variable (hbal : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)

/-- The label data return after three rotations with transported target values. -/
theorem rotateLabel_three (L : Src) :
    let hbal₁ := length_balanced_rotated u v w hbal
    let hbal₂ := length_balanced_rotated v (Fin.revPerm * w) (Fin.revPerm * u) hbal₁
    let hω₁ := rotPosVal_linearIndependent hω
    let hω₂ := rotPosVal_linearIndependent hω₁
    let hm₁ := rotPosVal_strictMonge hm
    let hm₂ := rotPosVal_strictMonge hm₁
    HEq (rotateLabel hbal₂ hω₂ hm₂ (rotateLabel hbal₁ hω₁ hm₁ (rotateLabel hbal hω hm L))).val
        L.val := by
  let hbal₁ := length_balanced_rotated u v w hbal
  let hbal₂ := length_balanced_rotated v (Fin.revPerm * w) (Fin.revPerm * u) hbal₁
  let hω₁ := rotPosVal_linearIndependent hω
  let hω₂ := rotPosVal_linearIndependent hω₁
  let hm₁ := rotPosVal_strictMonge hm
  let hm₂ := rotPosVal_strictMonge hm₁
  let L₁ := rotateLabel hbal hω hm L
  obtain ⟨W₁⟩ : Nonempty (LabelRotationStep L L₁) := rotateLabel_step hbal hω hm L
  let g₁ := rotatedTarget W₁.target W₁.left
  have hg₁ := rotatedTarget_valued W₁.valuedTarget hm W₁.factors
  obtain ⟨U₁, τ₁, V₁, hFac₁⟩ := exists_thirdFlag_factor g₁
    (bottomLeftMinor_ne_zero_pert (isMongeTarget_of_valued hg₁ hm₁))
  obtain ⟨L₂, q₂, hq₂, hVal₂, hRep₂⟩ :=
    exists_rotated_label_at_chart hbal₁ hω₁ hm₁ L₁ hg₁ hFac₁ W₁.rotatedSolution
  let W₂ : LabelRotationStep L₁ L₂ :=
    ⟨g₁, U₁, τ₁, V₁, W₁.rotated, q₂, hg₁, hFac₁, W₁.rotatedSolution, W₁.rotatedValues,
      hq₂, hVal₂, hRep₂⟩
  let g₂ := rotatedTarget g₁ U₁
  have hg₂ := rotatedTarget_valued hg₁ hm₁ hFac₁
  obtain ⟨U₂, τ₂, V₂, hFac₂⟩ := exists_thirdFlag_factor g₂
    (bottomLeftMinor_ne_zero_pert (isMongeTarget_of_valued hg₂ hm₂))
  obtain ⟨L₃, q₃, hq₃, hVal₃, hRep₃⟩ :=
    exists_rotated_label_at_chart hbal₂ hω₂ hm₂ L₂ hg₂ hFac₂ hq₂
  let W₃ : LabelRotationStep L₂ L₃ :=
    ⟨g₂, U₂, τ₂, V₂, q₂, q₃, hg₂, hFac₂, hq₂, hVal₂, hq₃, hVal₃, hRep₃⟩
  change HEq (rotateLabel hbal₂ hω₂ hm₂ (rotateLabel hbal₁ hω₁ hm₁ L₁)).val L.val
  rw [rotateLabel_eq_of_step hbal₁ hω₁ hm₁ W₂, rotateLabel_eq_of_step hbal₂ hω₂ hm₂ W₃]
  let p := chartFlagPair (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) W₁.source
  let p₁ := rotatedFlagPair W₁.target W₁.left p.1
  let p₂ := rotatedFlagPair g₁ U₁ p₁.1
  let p₃ := rotatedFlagPair g₂ U₂ p₂.1
  have hRep₂' : SameFlagPair
      (chartFlagPair (Fin.revPerm * (Fin.revPerm * w))
        (Fin.revPerm * (Fin.revPerm * (Fin.revPerm * u)))
        (Fin.revPerm * (Fin.revPerm * v)) q₂) p₂ :=
    hRep₂.trans (rotatedFlagPair_congr_first W₁.flags.1)
  have hRep₃' : SameFlagPair
      (chartFlagPair (Fin.revPerm * (Fin.revPerm * (Fin.revPerm * u)))
        (Fin.revPerm * (Fin.revPerm * (Fin.revPerm * v)))
            (Fin.revPerm * (Fin.revPerm * (Fin.revPerm * w))) q₃) p₃ :=
    hRep₃.trans (rotatedFlagPair_congr_first hRep₂'.1)
  let Δ := W₁.diagonal * diagonal (fun i => (W₁.target i i)⁻¹)
  let d (i : Fin n) := Δ i i
  have hDiag₀ (i : Fin n) : W₁.target i i ≠ 0 := (W₁.valuedTarget.2 (LowerPos.mk i i le_rfl)).1
  have hΔ : Δ = diagonal d := by
    apply eq_diagonal_of
    intro i j h
    change (W₁.diagonal * diagonal (fun i => (W₁.target i i)⁻¹)) i j = 0
    rw [Matrix.mul_diagonal, W₁.factors.2.1.1 i j h, zero_mul]
  have hd (i : Fin n) : d i ≠ 0 := by
    change (W₁.diagonal * diagonal (fun i => (W₁.target i i)⁻¹)) i i ≠ 0
    rw [Matrix.mul_diagonal]
    exact mul_ne_zero (W₁.factors.2.1.2 i).ne_zero (inv_ne_zero (hDiag₀ i))
  have hΔInv : Ring.inverse Δ = diagonal (fun i => (d i)⁻¹) := by
    have hid : Δ * diagonal (fun i => (d i)⁻¹) = 1 := by
      rw [hΔ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))
    exact ring_inverse_eq hid (mul_eq_one_symm hid)
  let g₃ := rotatedTarget g₂ U₂
  have hg₃ := rotatedTarget_valued hg₂ hm₂ hFac₂
  have hG₃ : g₃ = Δ * W₁.target * Ring.inverse Δ :=
    (rotatedTarget_three W₁.valuedTarget.1 hDiag₀ W₁.factors hFac₁ hFac₂ rfl rfl).2
  rw [hΔInv, hΔ] at hG₃
  have ha := bruhatLE_rev_mul_iff.mpr L.property.1
  have ha' := bruhatLE_rev_mul_iff.mpr L.property.2.1
  have hPair := isPairSolution_of_chartSolution ha ha' W₁.sourceSolution
  have hFlags : SameFlagPair (Δ * p.1, Δ * p.2) p₃ :=
    rotatedFlagPair_three W₁.valuedTarget.1 hDiag₀ W₁.factors hFac₁ hFac₂ rfl rfl hPair
  rw [hΔ] at hFlags
  exact label_eq_of_diagRelated_chartPairs
    (A := Fin.revPerm * (Fin.revPerm * (Fin.revPerm * u)))
    (A' := Fin.revPerm * (Fin.revPerm * (Fin.revPerm * v)))
    (Z := Fin.revPerm * (Fin.revPerm * (Fin.revPerm * w)))
    (by rw [rev_mul_rev_mul]) (by rw [rev_mul_rev_mul]) (by rw [rev_mul_rev_mul])
    ((mem_consistentLabels _ _ _ _).mp L.property.2.2).1
    ((mem_consistentLabels _ _ _ _).mp L₃.property.2.2).1
    hω (rotPosVal_linearIndependent hω₂) ha ha' (card_allowedPos_add_numParams u v w hbal ha ha')
    W₁.valuedTarget hg₃ W₁.sourceSolution hq₃ W₁.sourceValues hVal₃ d hd hG₃
        (hFlags.trans hRep₃'.symm)

/-- Rotation is injective because the next two rotations recover the label. -/
theorem rotateLabel_injective : Function.Injective (rotateLabel hbal hω hm) := by
  intro L M h
  have hL := rotateLabel_three hbal hω hm L
  have hM := rotateLabel_three hbal hω hm M
  dsimp only at hL hM
  rw [h] at hL
  exact Subtype.ext (eq_of_heq (hL.symm.trans hM))

private theorem label_weight_eq_of_heq {d e : ℕ} {L : Label n d} {L' : Label n e}
    (h : HEq L L') (hd : d = e) : L.weight = L'.weight := by
  subst e
  exact congrArg Label.weight (eq_of_heq h)

/-- The determinant weights agree because each of the three rotations cannot
lower the weight and the third returns the starting label. -/
theorem rotateLabel_weight_eq (L : Src) : (rotateLabel hbal hω hm L).val.weight = L.val.weight := by
  let hbal₁ := length_balanced_rotated u v w hbal
  let hbal₂ := length_balanced_rotated v (Fin.revPerm * w) (Fin.revPerm * u) hbal₁
  let hω₁ := rotPosVal_linearIndependent hω
  let hω₂ := rotPosVal_linearIndependent hω₁
  let hm₁ := rotPosVal_strictMonge hm
  let hm₂ := rotPosVal_strictMonge hm₁
  let L₁ := rotateLabel hbal hω hm L
  let L₂ := rotateLabel hbal₁ hω₁ hm₁ L₁
  have h₁ := rotateLabel_weight_le hbal₁ hω₁ hm₁ L₁
  have h₂ := rotateLabel_weight_le hbal₂ hω₂ hm₂ L₂
  have h₃ :=
      label_weight_eq_of_heq (rotateLabel_three hbal hω hm L) (by simp only [rev_mul_rev_mul])
  exact le_antisymm ((h₁.trans h₂).trans_eq h₃) (rotateLabel_weight_le hbal hω hm L)

end Counting
