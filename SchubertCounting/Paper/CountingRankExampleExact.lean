module

public import SchubertCounting.Paper.CountingRankPathUnscale
public import SchubertCounting.Paper.CountingRankLabelValues
public import SchubertCounting.Paper.CountingRankPuiseuxConsistency
public import SchubertCounting.Paper.CountingRankValuationFirst
public import SchubertCounting.Paper.CountingRankValuationSecond
public import SchubertCounting.Paper.CountingRankLabelExhaustion

/-! # Consistency and exhaustion of the two rank-fourteen labels -/

@[expose] public section

namespace Counting.RankExample

open PathValuation ForestReduction SeriesFields IterPuiseux Matrix

local notation "N" => numLower 14
local notation "K" => IterPuiseux N
local notation "ν" => IterPuiseux.val N
local notation "a" => Fin.revPerm * exampleU
local notation "b" => Fin.revPerm * exampleV
local notation "z" => exampleZ

private theorem fin_mk_eq {m k : ℕ} (hk : k < m) (j : Fin m) (h : k = j.val) :
    (⟨k, hk⟩ : Fin m) = j := Fin.ext h

/-- The component of a geometric output is the anchor of its label. -/
theorem exampleWalkRoot_at_label (second : Bool) (e : LowerPos 14) :
    exampleWalkRoot second (exampleWalkOutput second (examplePosition.symm e)) =
      exampleWalkOutput second (examplePosition.symm ((exampleLabel second).anchor e)) := by
  obtain ⟨i, rfl⟩ := examplePosition.surjective e
  rw [OrderIso.symm_apply_apply, exampleWalkRoot_eq_output]
  have hv := exampleWalkProfile_at_output second i
  have hb : (exampleOutputProfile second i).root < 105 := by
    rw [← hv]
    exact exampleWalkProfile_root_bound second (exampleWalkOutput second i)
  have h : (exampleAnchorIndex second i).val = (exampleOutputProfile second i).root :=
    Nat.mod_eq_of_lt hb
  rw [exampleLabel_anchor_at, OrderIso.symm_apply_apply]
  have hRootVal : (exampleWalkProfile second (exampleWalkOutput second i)).root =
      (exampleAnchorIndex second i).val := by
    rw [hv]
    exact h.symm
  have he := fin_mk_eq (exampleWalkProfile_root_bound second (exampleWalkOutput second i))
    (exampleAnchorIndex second i) hRootVal
  rw [he]

/-- A checked path supplies the exact label of its incidence graph for the
standard lower-target weights. -/
theorem exampleLabel_consistent_of_path {second : Bool} (hV : CheckedValuationPath second) :
    IsConsistent a b z stdWeight (exampleLabel second) := by
  let L := exampleLabel second
  have hL := exampleLabel_isLabel second
  let T := valuedTarget (stdWeight (n := 14))
  have hT := isValuedTarget_valuedTarget (stdWeight (n := 14))
  let q := examplePathParameters second
  have hq (i : Fin exampleParamCount) : q i ≠ 0 := monomial_ne_zero N _
  have hqv (i : Fin exampleParamCount) : valVec N (q i) = L.values stdWeight i := by
    rw [← exampleParameterValues_eq_values hV]
    exact valVec_monomial _ _
  apply isConsistent_of_puiseux_consistentAt hL hT hq linearIndependent_stdWeight hqv
  obtain ⟨A, F, hA, hPar, hComp, hRed⟩ := examplePath_integral hV
  let out (e : LowerPos 14) := exampleWalkOutput second (examplePosition.symm e)
  let scale (e : LowerPos 14) := exampleWalkScale second (out e)
  let r (j : AllowedPos z) := out (anchorRows z L j)
  have hOut : Function.Injective out :=
    (exampleWalkOutput_injective second).comp examplePosition.symm.injective
  let root : AllowedPos z ↪ Fin 412 := ⟨r, hOut.comp (anchorRows_injective hL.card_anchor)⟩
  have hScale (e : LowerPos 14) : ν (scale e) = ν (T e.row e.col) := by
    obtain ⟨i, rfl⟩ := examplePosition.surjective e
    have hVal := hT.2 (examplePosition i)
    rw [val_of_ne_zero N hVal.1, hVal.2]
    change ν (exampleWalkScale second
      (exampleWalkOutput second (examplePosition.symm (examplePosition i)))) = _
    rw [OrderIso.symm_apply_apply, exampleWalkScale_output_value hV]
  have hRoot (j : AllowedPos z) : F.parent (root j) = root j := by
    have he := exampleWalkRoot_at_label second (anchorRows z L j)
    rw [anchor_anchorRows hL.card_anchor j] at he
    change exampleWalkRoot second (root j) = root j at he
    rw [hPar, ← he]
    exact exampleWalkParent_root second (root j)
  have hNone (j : AllowedPos z) : examplePathRows second (root j) = none := by
    have hp := hRoot j
    rw [hPar] at hp
    have hr := (exampleWalkParent_fixed_iff second (root j)).mp hp
    cases hs : exampleWalkStep second (root j) with
    | root o v => simp only [examplePathRows, hs]
    | edge e p c => simp [hs, ExampleWalkStep.rootIndex] at hr
  have hRootRow (j : AllowedPos z) (i : Fin 412) :
      A (root j) i = if i = root j then 1 else 0 := by
    apply Subtype.ext
    rw [hA]
    simp [pathSquare, hNone j, apply_ite]
  have hComponent (e : LowerPos 14) : F.root (out e) = root (labelCol hL e) := by
    rw [hComp]
    change exampleWalkRoot second (out e) = out (anchorRows z L (labelCol hL e))
    rw [anchorRows_labelCol]
    exact exampleWalkRoot_at_label second e
  refine labelConsistentAt_of_normalized_forest ν L hL T q scale
    (fun e => monomial_ne_zero N _) hScale A F hRed root out hRoot hRootRow
    (fun _ => rfl) hComponent ?_

  intro j y hy
  let R := (ν).toValuation.valuationSubring
  let yK : Fin 412 → K := fun i => ↑(y i)
  have hM : A.map R.subtype = pathSquare (examplePathRows second) := Matrix.ext hA
  have hY : pathSquare (examplePathRows second) *ᵥ yK = fun i => if i = root j then 1 else 0 := by
    funext i
    rw [← hM]
    change (A.map R.subtype *ᵥ (R.subtype ∘ y)) i = _
    rw [← RingHom.map_mulVec, hy]
    by_cases hi : i = root j <;> simp [hi]
  have hEquations := examplePathUpdates_hold second yK fun i hNo => by
    have hi : i ≠ root j := by
      rintro rfl
      have hp := hRoot j
      rw [hPar] at hp
      have hh := (exampleWalkParent_fixed_iff second (root j)).mp hp
      rw [hNo] at hh
      cases hh
    exact (congrFun hY i).trans (ite_eq_right hi)
  obtain ⟨s, hs⟩ := exampleUpdates_incidence q (exampleWalkAssignment second yK) hEquations
  refine ⟨s, fun e => (hs e).trans ?_⟩
  obtain ⟨i, rfl⟩ := examplePosition.surjective e
  dsimp only [out, scale]
  rw [OrderIso.symm_apply_apply]
  have hr := exampleWalkAssignment_final second yK i
  have hCoeff : (↑(y (exampleWalkOutput second i)) : K) = yK (exampleWalkOutput second i) := rfl
  rw [hCoeff]
  exact hr

open Classical in
/-- The two checked paths exhaust the coefficient three, with weights
two and one in the order of the appendix. -/
theorem exampleLabels_of_checkedPaths (h₁ : CheckedValuationPath false)
    (h₂ : CheckedValuationPath true) :
    consistentLabels a b z stdWeight = {exampleLabel false, exampleLabel true} ∧
      (exampleLabel false).weight = 2 ∧ (exampleLabel true).weight = 1 ∧
      SchubertIntersections.schubertCoefficient exampleU exampleV exampleW = 3 := by
  obtain ⟨hw₁, hw₂⟩ := exampleLabel_weight_pair
  exact ⟨example_consistentLabels_eq
      (exampleLabel_consistent_of_path h₁) (exampleLabel_consistent_of_path h₂),
    hw₁, hw₂, example_schubert_count⟩

open Classical in
/-- The two appendix paths certify exactly two consistent labels, of weights
two and one. Their weights exhaust the independent Schubert count. -/
theorem example_labels_exact :
    consistentLabels a b z stdWeight = {exampleLabel false, exampleLabel true} ∧
      (exampleLabel false).weight = 2 ∧ (exampleLabel true).weight = 1 ∧
      SchubertIntersections.schubertCoefficient exampleU exampleV exampleW = 3 :=
  exampleLabels_of_checkedPaths first_path_valuations second_path_valuations

end Counting.RankExample
