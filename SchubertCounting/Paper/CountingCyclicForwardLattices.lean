module

public import SchubertCounting.Paper.CountingCyclicForwardSolutionField
public import SchubertCounting.Paper.CountingCyclicLabelSymmetry
public import SchubertCounting.Paper.CountingCyclicWitnessClasses
public import SchubertCounting.Paper.CountingVectorsCostsInt

/-! # The ambient value lattices of a forward rotation -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ}

/-- Forgetting the lexicographic order on `Fin b → ℚ`, as an additive map. -/
abbrev lexVector (b : ℕ) : Lex (Fin b → ℚ) →+ (Fin b → ℚ) :=
  (ofLexAddEquiv (Fin b → ℚ)).toAddMonoidHom

private theorem lexVector_value {x : IterPuiseux b} (hx : x ≠ 0) :
    lexVector b (val0 (val b) x) = valVec b x := by
  rw [val0, val_of_ne_zero b hx]
  rfl

private theorem const_value (c : ℂ) (hc : c ≠ 0) :
    val b (algebraMap ℂ (IterPuiseux b) c) = 0 := by
  rw [val_of_ne_zero b ((map_ne_zero _).mpr hc), valVec_algebraMap b hc]
  rfl

/-- The label's value equations express every lower value relative to its anchor. -/
theorem Label.values_satisfyRows {d : ℕ} {z : Equiv.Perm (Fin n)}
    {L : Label n d} (hL : L.IsLabel z) (ω : LowerPos n → Fin b → ℚ) :
    ∀ e, ω e - ω (L.anchor e) = ∑ i, L.row e i • L.values ω i := by
  intro e
  by_cases he : L.anchor e = e
  · simp [he, hL.row_anchor e he]
  · simpa only [rowVal, Int.cast_smul_eq_zsmul] using (L.rowVal_values hL ω he).symm

/-- The target and solution value groups of a realized label. -/
theorem valuedChart_field_lattices {a a' z : Equiv.Perm (Fin n)}
    {ω : LowerPos n → Fin b → ℚ} (hω : LinearIndependent ℚ ω)
    {L : Label n (numParams a a' z)} (hL : L.IsLabel z) (hA : IsConsistent a a' z ω L)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {g : Matrix (Fin n) (Fin n) (IterPuiseux b)} (hg : IsValuedTarget ω g)
    {q : Fin (numParams a a' z) → IterPuiseux b} (hq : ChartSolution a a' z g q)
    (hVal : ∀ i, valVec b (q i) = L.values ω i) :
    fieldValueLattice (val b) (lexVector b) (chartTargetField (k := ℂ) g) =
      AddSubgroup.closure (Set.range ω) ∧
    fieldValueLattice (val b) (lexVector b) (chartSolutionField (k := ℂ) g q) =
      AddSubgroup.closure (Set.range (L.anchorParamValues z ω (L.values ω))) := by
  let W := L.values ω
  let ψ := lexVector b
  let G (e : LowerPos n) := g e.row e.col
  have hG (e : LowerPos n) : G e ≠ 0 := (hg.2 e).1
  have hGv : (fun e => ψ (val0 (val b) (G e))) = ω :=
    funext fun e => (lexVector_value (hG e)).trans (hg.2 e).2
  have hqv : (fun j => ψ (val0 (val b) (q j))) = W :=
    funext fun j => (lexVector_value (hq.1 j)).trans (hVal j)
  have hqInd : LinearIndependent ℚ (fun j => valVec b (q j)) :=
    (funext hVal).symm ▸ L.linearIndependent_values hL hω
  have hDet := (aeval_valVec hq.1 hqInd hA.1).1
  rw [← (show anchorDetOver a a' z ℂ L = anchorDet a a' z L from anchorDetZ_map a a' z L),
    aeval_anchorDetOver] at hDet
  obtain ⟨-, s, hs⟩ := (chartSolution_iff ha ha' hg.1
    (fun i => hG (LowerPos.mk i i le_rfl))).mp hq
  have hInd := hGv.symm ▸ hω
  have hrow : ∀ e, ψ (val0 (val b) (G e)) - ψ (val0 (val b) (G (L.anchor e))) =
      ∑ i, L.row e i • ψ (val0 (val b) (q i)) := by
    change ∀ e, (fun e => ψ (val0 (val b) (G e))) e -
      (fun e => ψ (val0 (val b) (G e))) (L.anchor e) =
        ∑ i, L.row e i • (fun i => ψ (val0 (val b) (q i))) i
    rw [hGv, hqv]
    exact Label.values_satisfyRows hL ω
  constructor
  · change fieldValueLattice (val b) ψ (IntermediateField.adjoin ℂ (Set.range G)) = _
    rw [fieldValueLattice_adjoin (val b) ψ const_value hG hInd, hGv]
  · have h := chart_field_value_lattice (val b) ψ const_value hL G q s hs hDet hG hq.1 hInd hrow
    rw [hGv, hqv] at h
    exact h

variable {u v w : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}

local notation "a" => (Fin.revPerm * u)
local notation "aRight" => (Fin.revPerm * v)
local notation "z" => (Fin.revPerm * w)
local notation "ar" => (Fin.revPerm * v)
local notation "br" => (Fin.revPerm * (Fin.revPerm * w))
local notation "zr" => (Fin.revPerm * (Fin.revPerm * u))
local notation "Src" => CyclicLabels u v w ω
local notation "Dst" => CyclicLabels v (Fin.revPerm * w) (Fin.revPerm * u) (rotPosVal ω)

/-- Both intermediate fields of a labeled rotation agree inside the ambient field. -/
theorem LabelRotationStep.fields_eq {L : Src} {L' : Dst} (S : LabelRotationStep L L') :
    chartTargetField (k := ℂ) (rotatedTarget S.target S.left) = chartTargetField S.target ∧
    chartSolutionField (k := ℂ) (rotatedTarget S.target S.left) S.rotated =
      chartSolutionField S.target S.source := by
  have hd (i : Fin n) := (S.valuedTarget.2 (LowerPos.mk i i le_rfl)).1
  have ha := bruhatLE_rev_mul_iff.mpr L.property.1
  have ha' := bruhatLE_rev_mul_iff.mpr L.property.2.1
  have hb := bruhatLE_rev_mul_iff.mpr L'.property.1
  have hb' := bruhatLE_rev_mul_iff.mpr L'.property.2.1
  exact ⟨rotatedTarget_field_eq S.valuedTarget.1 hd S.factors,
    rotatedChartSolution_field_eq S.valuedTarget.1 hd S.factors ha ha' hb hb'
      S.sourceSolution S.rotatedSolution.1 S.flags⟩

end Counting
