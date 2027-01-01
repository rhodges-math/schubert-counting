module

public import SchubertCounting.Paper.CountingMinorCancellationOutputValues
public import SchubertCounting.Paper.CountingAnchorGraphValueTest
public import SchubertCounting.Paper.CountingRankPuiseuxConsistency
public import SchubertCounting.Paper.CountingCyclicForwardLattices
public import Mathlib.Algebra.Order.Module.Equiv

/-! # Consistency of the concrete rank-four cancellation label -/

@[expose] public section

namespace Counting

open Matrix SeriesFields IterPuiseux

/-- If the Puiseux anchor graph at the prescribed parameter values has the
target valuation in each output, the label passes the polynomial
consistency test. -/
theorem isConsistent_of_puiseux_anchorGraph {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
    {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (T : Matrix (Fin n) (Fin n) (IterPuiseux b)) (hT : IsValuedTarget ω T)
    (q : Fin (numParams a a' z) → IterPuiseux b) (hq : ∀ i, q i ≠ 0)
    (hQ : ∀ i, valVec b (q i) = L.values ω i)
    (hGraph : let M := paramMatrix a a' z q
      let J := anchorRows z L
      let B := M.submatrix J id
      let t (j : AllowedPos z) := T (J j).row (J j).col
      IsUnit B.det ∧ ∀ e : LowerPos n, val b (((M * B⁻¹) *ᵥ t) e) = val b (T e.row e.col)) :
    IsConsistent a a' z ω L := by
  have hGVal (e : LowerPos n) : val0 (val b) (T e.row e.col) = toLex (ω e) := by
    rw [val0, val_of_ne_zero b (hT.2 e).1, (hT.2 e).2]
    rfl
  have hQVal (i : Fin (numParams a a' z)) : val0 (val b) (q i) = toLex (L.values ω i) := by
    rw [val0, val_of_ne_zero b (hq i), hQ i]
    rfl
  let E := toLexLinearEquiv ℚ (Fin b → ℚ)
  have hFrame : LinearIndependent ℚ (fun e : LowerPos n => val0 (val b) (T e.row e.col)) := by
    simp only [hGVal]
    exact hω.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  have hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 (val b) (T e.row e.col))
      (fun i => val0 (val b) (q i)) := by
    intro e
    simp only [hGVal, hQVal]
    have h := congrArg E (Label.values_satisfyRows hL ω e)
    simpa only [E, map_sub, map_sum, map_zsmul, coe_toLexLinearEquiv] using h
  have hConst (c : ℂ) (hc : c ≠ 0) : val b (algebraMap ℂ (IterPuiseux b) c) = 0 := by
    rw [val_of_ne_zero b ((map_ne_zero _).mpr hc), valVec_algebraMap b hc]
    rfl
  let J := anchorRows z L
  let t (j : AllowedPos z) := T (J j).row (J j).col
  have hC : LabelConsistentAt (k := ℂ) (a := a) (a' := a') (z := z) (val b) L hL T q :=
    (labelConsistentAt_iff_anchorGraph_value (k := ℂ) (a := a) (a' := a') (z := z)
      (val b) L hL T (fun e => (hT.2 e).1) hFrame q hq hConst hCarry t
      (fun j => (hT.2 (J j)).1) (fun _ => rfl) hGraph.1).mpr hGraph.2
  exact isConsistent_of_puiseux_consistentAt hL hT hq hω hQ hC

private theorem ex2_puiseux_anchor_graph {b : ℕ} (ω : LowerPos 4 → Fin b → ℚ)
    (hM : IsStrictMonge ω) :
    let T := valuedTarget ω
    let q (i : Fin 4) := monomial b (ex2CancellationValues ω i)
    let M := paramMatrix ex2A ex2A' ex2Z q
    let J := anchorRows ex2Z ex2ExampleLabel
    let B := M.submatrix J id
    let t (j : AllowedPos ex2Z) := T (J j).row (J j).col
    IsUnit B.det ∧ ∀ e : LowerPos 4, val b (((M * B⁻¹) *ᵥ t) e) = val b (T e.row e.col) := by
  intro T q M J B t
  let g (e : LowerPos 4) := T e.row e.col
  have hT := isValuedTarget_valuedTarget ω
  have hg (e) : g e ≠ 0 := (hT.2 e).1
  have hq (i) : q i ≠ 0 := monomial_ne_zero b _
  have hGVal (e) : val0 (val b) (g e) = toLex (ω e) := by
    rw [val0, val_of_ne_zero b (hg e), show valVec b (g e) = ω e from (hT.2 e).2]
    rfl
  have hQVal (i : Fin 4) : val0 (val b) (q i) = toLex (ex2CancellationValues ω i) := by
    change val0 (val b) (monomial b (ex2CancellationValues ω i)) = _
    rw [val0, val_monomial]
    rfl
  have hVec : (![q 0, q 1, q 2, q 3] : Fin 4 → IterPuiseux b) = q := by
    funext i
    fin_cases i <;> rfl
  have hGraph :
      IsUnit B.det ∧ (M * B⁻¹) *ᵥ (g ∘ J) = ex2AnchoredOutput g (q 0) (q 1) (q 2) (q 3) := by
    have h := ex2_anchorGraph_eq g (q 0) (q 1) (q 2) (q 3) (hq 1) (hq 2) (hq 3)
    dsimp only at h
    rw [hVec] at h
    exact h
  refine ⟨hGraph.1, fun e => ?_⟩
  change val b (((M * B⁻¹) *ᵥ (g ∘ J)) e) = val b (g e)
  rw [hGraph.2]
  refine ex2_anchoredOutput_values (val b) g ω hM hg hGVal _ _ _ _ (hq 0) (hq 1) (hq 2) (hq 3) ?_ e
  rw [hVec]
  exact hQVal

/-- The literal cancellation label is consistent for every independent
strictly Monge weight frame. -/
theorem isConsistent_ex2ChartLabel_of_monge {b : ℕ} (ω : LowerPos 4 → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) (hM : IsStrictMonge ω) :
    IsConsistent ex2A ex2A' ex2Z ω ex2ChartLabel := by
  let L := ex2ChartLabel
  let q (i : Fin 4) := monomial b (ex2CancellationValues ω i)
  let r : Fin (numParams ex2A ex2A' ex2Z) → IterPuiseux b := q
  have hq (i) : r i ≠ 0 := monomial_ne_zero b _
  have hW (i : Fin (numParams ex2A ex2A' ex2Z)) : valVec b (r i) = L.values ω i := by
    exact (valVec_monomial b (ex2CancellationValues ω i)).trans
      (congrFun (ex2_example_label_values ω) i).symm
  exact isConsistent_of_puiseux_anchorGraph (a := ex2A) (a' := ex2A') (z := ex2Z) ex2_chart_isLabel
    ω hω (valuedTarget ω) (isValuedTarget_valuedTarget ω) r hq hW (ex2_puiseux_anchor_graph ω hM)

attribute [local irreducible] ex2A ex2A' ex2Z ex2ExampleLabel

/-- The rank-four cancellation label has weight one and belongs to
the consistent labels at the standard Monge weights. -/
theorem ex_minor_cancellation_label :
    ex2ChartLabel ∈ consistentLabels ex2A ex2A' ex2Z stdWeight ∧ ex2ExampleLabel.weight = 1 := by
  have hC : IsConsistent ex2A ex2A' ex2Z (stdWeight (n := 4)) ex2ChartLabel :=
    isConsistent_ex2ChartLabel_of_monge stdWeight linearIndependent_stdWeight
        isStrictMonge_stdWeight
  exact ⟨(mem_consistentLabels ex2A ex2A' ex2Z stdWeight (L := ex2ChartLabel)).mpr
    ⟨ex2_chart_isLabel, hC⟩, ex2_example_label_weight⟩

end Counting
