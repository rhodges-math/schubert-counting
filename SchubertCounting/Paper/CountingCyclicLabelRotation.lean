module

public import SchubertCounting.Paper.CountingCyclicRotateCharts
public import SchubertCounting.Paper.CountingCyclicLabelValues
public import SchubertCounting.Paper.CountingCyclicValuedFibre
public import SchubertCounting.Paper.CountingFormula

/-! # Rotation induces a well-defined map on consistent labels -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ}

/-- The labels of a triple, with an empty set when either Bruhat comparison fails. -/
def CyclicLabels (u v w : Equiv.Perm (Fin n)) (ω : LowerPos n → Fin b → ℚ) :=
  {L : Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)) //
    (permutationCoxeterSystem n).BruhatLE u w ∧ (permutationCoxeterSystem n).BruhatLE v w ∧
      L ∈ consistentLabels (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω}

variable {u v w : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}

local notation "a" => (Fin.revPerm * u)
local notation "aRight" => (Fin.revPerm * v)
local notation "z" => (Fin.revPerm * w)
local notation "ar" => (Fin.revPerm * v)
local notation "br" => (Fin.revPerm * (Fin.revPerm * w))
local notation "zr" => (Fin.revPerm * (Fin.revPerm * u))
local notation "Src" => CyclicLabels u v w ω
local notation "Dst" => CyclicLabels v (Fin.revPerm * w) (Fin.revPerm * u) (rotPosVal ω)
local notation "K" => IterPuiseux b

/-- A single pair of corresponding chart solutions witnesses the rotation of their labels. -/
structure LabelRotationStep (L : Src) (L' : Dst) where
  /-- The valued lower target. -/
  target : Matrix (Fin n) (Fin n) K
  /-- The upper unipotent left factor of the target. -/
  left : Matrix (Fin n) (Fin n) K
  /-- The diagonal factor of the target. -/
  diagonal : Matrix (Fin n) (Fin n) K
  /-- The upper unipotent right factor of the target. -/
  right : Matrix (Fin n) (Fin n) K
  /-- The chart solution for the original triple. -/
  source : Fin (numParams a aRight z) → K
  /-- The chart solution for the rotated triple. -/
  rotated : Fin (numParams ar br zr) → K
  valuedTarget : IsValuedTarget ω target
  factors : IsFactor target left diagonal right
  sourceSolution : ChartSolution a aRight z target source
  sourceValues : ∀ i, valVec b (source i) = L.val.values ω i
  rotatedSolution : ChartSolution ar br zr (rotatedTarget target left) rotated
  rotatedValues : ∀ i, valVec b (rotated i) = L'.val.values (rotPosVal ω) i
  flags : SameFlagPair (chartFlagPair ar br zr rotated)
    (rotatedFlagPair target left (chartFlagPair a aRight z source).1)

variable (hbal : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)

include hbal hω hm

/-- Every consistent label occurs at every valued target of the given costs. -/
theorem exists_chartSolution_carryingLabel (L : Src)
    {g : Matrix (Fin n) (Fin n) K} (hg : IsValuedTarget ω g) :
    ∃ q, ChartSolution a aRight z g q ∧ ∀ i, valVec b (q i) = L.val.values ω i := by
  have hL := ((mem_consistentLabels a aRight z ω).mp L.property.2.2).1
  have hCount :=
      valuedTarget_card_lexLabel u v w hbal L.property.1 L.property.2.1 hg hω hm L.property.2.2
  have hNZ := hCount.trans_ne (Int.natAbs_ne_zero.mpr hL.det_ne)
  obtain ⟨x⟩ := (Nat.card_ne_zero.mp hNZ).1
  exact ⟨x.val, x.property⟩

/-- Rotating any chart solution produces a chart solution with a consistent
label at the transported costs. -/
theorem exists_rotated_label_at_chart (L : Src)
    {g U τ V : Matrix (Fin n) (Fin n) K} (hg : IsValuedTarget ω g) (hFac : IsFactor g U τ V)
    {q : Fin (numParams a aRight z) → K} (hq : ChartSolution a aRight z g q) :
    ∃ (L' : Dst) (r : Fin (numParams ar br zr) → K), ChartSolution ar br zr (rotatedTarget g U) r ∧
      (∀ i, valVec b (r i) = L'.val.values (rotPosVal ω) i) ∧
      SameFlagPair (chartFlagPair ar br zr r)
          (rotatedFlagPair g U (chartFlagPair a aRight z q).1) := by
  have ha := bruhatLE_rev_mul_iff.mpr L.property.1
  have hb := bruhatLE_rev_mul_iff.mpr L.property.2.1
  have hs := isPairSolution_rotated (fun i => (hg.2 (LowerPos.mk i i le_rfl)).1) hFac
    (isPairSolution_of_chartSolution ha hb hq)
  have haR := bruhatLE_of_inRichardson hs.1
  have hbR := bruhatLE_of_inRichardson hs.2.1
  obtain ⟨r, hr, hRep⟩ :=
      exists_rotated_chartSolution u v w hbal L.property.1 L.property.2.1 hg hω hm hFac hq
  obtain ⟨L', ⟨hMem, hVals⟩, -⟩ := chartSolution_unique_label_of_target
    v (Fin.revPerm * w) (Fin.revPerm * u) (length_balanced_rotated u v w hbal)
    (rotatedTarget_valued hg hm hFac) (rotPosVal_linearIndependent hω) (rotPosVal_strictMonge hm)
    haR hbR hr
  exact ⟨⟨L', bruhatLE_rev_mul_iff.mp haR, bruhatLE_rev_mul_iff.mp hbR, hMem⟩, r, hr, hVals, hRep⟩

/-- Witnesses with the same source label have the same rotated label. -/
theorem labelRotationStep_label_eq {L : Src} {L₁ L₂ : Dst}
    (W₁ : LabelRotationStep L L₁) (W₂ : LabelRotationStep L L₂) : L₁ = L₂ := by
  have ha := bruhatLE_rev_mul_iff.mpr L.property.1
  have hb := bruhatLE_rev_mul_iff.mpr L.property.2.1
  have haR := bruhatLE_rev_mul_iff.mpr L₁.property.1
  have hbR := bruhatLE_rev_mul_iff.mpr L₁.property.2.1
  obtain ⟨hLabel, hCons⟩ := (mem_consistentLabels a aRight z ω).mp L.property.2.2
  have hVals := rotatedChart_values_eq_of_label hLabel hCons hω
    (card_allowedPos_add_numParams u v w hbal ha hb) ha hb haR hbR
    W₁.valuedTarget W₂.valuedTarget W₁.sourceSolution W₂.sourceSolution W₁.sourceValues
        W₂.sourceValues
    W₁.factors W₂.factors W₁.rotatedSolution.1 W₂.rotatedSolution.1 W₁.flags W₂.flags
  obtain ⟨L₀, _, hUnique⟩ := chartSolution_unique_label_of_target
    v (Fin.revPerm * w) (Fin.revPerm * u) (length_balanced_rotated u v w hbal)
    (rotatedTarget_valued W₁.valuedTarget hm W₁.factors) (rotPosVal_linearIndependent hω)
    (rotPosVal_strictMonge hm) haR hbR W₁.rotatedSolution
  refine Subtype.ext ((hUnique L₁.val ⟨L₁.property.2.2, W₁.rotatedValues⟩).trans ?_)
  exact (hUnique L₂.val ⟨L₂.property.2.2, fun i => (hVals i).trans (W₂.rotatedValues i)⟩).symm

/-- A consistent label has exactly one rotated label. -/
theorem existsUnique_labelRotation (L : Src) : ∃! L' : Dst, Nonempty (LabelRotationStep L L') := by
  let g := valuedTarget ω
  have hg : IsValuedTarget ω g := isValuedTarget_valuedTarget ω
  obtain ⟨U, τ, V, hFac⟩ := exists_thirdFlag_factor g
    (bottomLeftMinor_ne_zero_pert (isMongeTarget_of_valued hg hm))
  obtain ⟨q, hq, hqV⟩ := exists_chartSolution_carryingLabel hbal hω hm L hg
  obtain ⟨L', r, hr, hrV, hRep⟩ := exists_rotated_label_at_chart hbal hω hm L hg hFac hq
  let W : LabelRotationStep L L' := ⟨g, U, τ, V, q, r, hg, hFac, hq, hqV, hr, hrV, hRep⟩
  exact ⟨L', ⟨W⟩, fun _ ⟨W'⟩ => labelRotationStep_label_eq hbal hω hm W' W⟩

/-- Rotation with the values transported along the flags. -/
noncomputable def rotateLabel (L : Src) : Dst :=
  (existsUnique_labelRotation hbal hω hm L).exists.choose

/-- The chosen rotated label has a witnessing pair. -/
theorem rotateLabel_step (L : Src) : Nonempty (LabelRotationStep L (rotateLabel hbal hω hm L)) :=
  (existsUnique_labelRotation hbal hω hm L).exists.choose_spec

/-- Any rotation witness identifies the image of the source label. -/
theorem rotateLabel_eq_of_step {L : Src} {L' : Dst} (W : LabelRotationStep L L') :
    rotateLabel hbal hω hm L = L' := by
  obtain ⟨W₀⟩ := rotateLabel_step hbal hω hm L
  exact labelRotationStep_label_eq hbal hω hm W₀ W

end Counting
