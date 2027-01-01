module

public import SchubertCounting.Paper.CountingBlockCoefficient
public import SchubertCounting.Paper.CountingBlockLabelPair
public import SchubertCounting.Paper.CountingBlockPuiseuxLabels
public import SchubertCounting.Paper.CountingBlockStdTargets
public import SchubertCounting.Paper.CountingBlockWeightTransport
public import SchubertCounting.Paper.CountingMembershipVanish

/-! # Consistent labels of a direct sum of two Schubert triples -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA FinitaryPerm SchubertIntersections SeriesFields IterPuiseux

/-- The consistent labels at the manuscript's standard weights. -/
abbrev StdChartLabels {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  ↥(consistentLabels (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) stdWeight)

private abbrev MonomialChartSolutions {n b : ℕ} (u v w : Equiv.Perm (Fin n))
    (ω : LowerPos n → Fin b → ℚ) :=
  {q // ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) (valuedTarget ω) q}

/-- The balance equation and Bruhat conditions follow from a nonzero coefficient. -/
theorem chart_conditions_of_coeff_ne_zero {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hc : schubertCoefficient u v w ≠ 0) :
    (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v ∧
    (permutationCoxeterSystem n).BruhatLE u w ∧ (permutationCoxeterSystem n).BruhatLE v w := by
  have hb : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v := by
    rw [coxeterLength_eq_finLength, coxeterLength_eq_finLength, coxeterLength_eq_finLength]
    exact of_not_not (fun h => hc (schubertCoefficient_of_not_balanced u v w h))
  exact ⟨hb, of_not_not fun h => hc (schubertCoefficient_eq_zero_of_not_le u v w hb h)⟩

private theorem exists_monomialSolutions_block_equiv {m n : ℕ}
    (u v w : Equiv.Perm (Fin m)) (U V W : Equiv.Perm (Fin n))
    (huG : (permutationCoxeterSystem (m + n)).BruhatLE (blockSumPerm u U) (blockSumPerm w W))
    (hvG : (permutationCoxeterSystem (m + n)).BruhatLE (blockSumPerm v V) (blockSumPerm w W))
    (huL : (permutationCoxeterSystem n).BruhatLE U W)
    (hvL : (permutationCoxeterSystem n).BruhatLE V W)
    (huH : (permutationCoxeterSystem m).BruhatLE u w)
    (hvH : (permutationCoxeterSystem m).BruhatLE v w) :
    let ωL := blockWeightMap 0 (by simpa only [Nat.zero_add] using Nat.le_add_left n m) ∘
      stdWeight (n := n)
    let ωH := blockWeightMap n (Nat.add_comm n m).le ∘ stdWeight (n := m)
    let b := numLower (m + n)
    ∃ e : MonomialChartSolutions (blockSumPerm u U) (blockSumPerm v V) (blockSumPerm w W)
        (stdWeight (n := m + n)) ≃
          MonomialChartSolutions U V W ωL × MonomialChartSolutions u v w ωH,
      ∀ q r, (∀ i, valVec b (q.val i) = valVec b (r.val i)) ↔
        (∀ i, valVec b ((e q).1.val i) = valVec b ((e r).1.val i)) ∧
        (∀ i, valVec b ((e q).2.val i) = valVec b ((e r).2.val i)) := by
  intro ωL ωH b
  let T := valuedTarget (stdWeight (n := m + n))
  let aL := (Fin.revPerm : Equiv.Perm (Fin n)) * U
  let aL' := (Fin.revPerm : Equiv.Perm (Fin n)) * V
  let zL := (Fin.revPerm : Equiv.Perm (Fin n)) * W
  let aH := (Fin.revPerm : Equiv.Perm (Fin m)) * u
  let aH' := (Fin.revPerm : Equiv.Perm (Fin m)) * v
  let zH := (Fin.revPerm : Equiv.Perm (Fin m)) * w
  have hT := isValuedTarget_valuedTarget (stdWeight (n := m + n))
  let e₀ := chartSolutionOppBlockSumEquivProd u v w U V W T hT.1
    (fun i => (hT.2 (LowerPos.mk i i le_rfl)).1)
    (bruhatLE_rev_mul_iff.mpr huG) (bruhatLE_rev_mul_iff.mpr hvG)
    (bruhatLE_rev_mul_iff.mpr huL) (bruhatLE_rev_mul_iff.mpr hvL)
    (bruhatLE_rev_mul_iff.mpr huH) (bruhatLE_rev_mul_iff.mpr hvH)
  have hL : lowChartTarget T = valuedTarget ωL := lowChartTarget_valuedTarget_stdWeight m n
  have hH : highChartTarget T = valuedTarget ωH := highChartTarget_valuedTarget_stdWeight m n
  let eL : {q // ChartSolution aL aL' zL (lowChartTarget T) q} ≃ MonomialChartSolutions U V W ωL :=
    Equiv.subtypeEquivRight fun q => by rw [hL]
  let eH : {q // ChartSolution aH aH' zH (highChartTarget T) q} ≃ MonomialChartSolutions u v w ωH :=
    Equiv.subtypeEquivRight fun q => by rw [hH]
  let e := e₀.trans (Equiv.prodCongr eL eH)
  refine ⟨e, fun q r => ?_⟩
  let hx := paramCount_opposite_blockSum u w U W
  let hy := paramCount_opposite_blockSum v w V W
  change (∀ i, valVec b (q.val i) = valVec b (r.val i)) ↔
    (∀ i, valVec b (lowBlockParameters hx hy q.val i) =
      valVec b (lowBlockParameters hx hy r.val i)) ∧
    (∀ i, valVec b (highBlockParameters hx hy q.val i) =
      valVec b (highBlockParameters hx hy r.val i))
  constructor
  · intro h
    exact ⟨fun i => h ((blockParamEquiv hx hy).symm (Sum.inl i)),
      fun i => h ((blockParamEquiv hx hy).symm (Sum.inr i))⟩
  · rintro ⟨hl, hh⟩ i
    obtain ⟨j | j, rfl⟩ := (blockParamEquiv hx hy).symm.surjective i
    · exact hl j
    · exact hh j

private theorem finsetSubtypeEquiv {α : Type*} {s t : Finset α} (h : s = t) :
    ∃ e : ↥s ≃ ↥t, ∀ j, (e j).val = j.val := by
  subst t
  exact ⟨Equiv.refl _, fun _ => rfl⟩

/-- The labels of a two-block problem are pairs of the two component
labels. The first component refers to the low value block of the opposite
permutations. Determinant weights multiply. -/
theorem exists_stdChartLabels_blockSum_equiv {m n : ℕ}
    (u v w : Equiv.Perm (Fin m)) (U V W : Equiv.Perm (Fin n))
    (hcH : schubertCoefficient u v w ≠ 0) (hcL : schubertCoefficient U V W ≠ 0) :
    ∃ e : StdChartLabels (blockSumPerm u U) (blockSumPerm v V) (blockSumPerm w W) ≃
        StdChartLabels U V W × StdChartLabels u v w,
      ∀ j, j.val.weight = (e j).1.val.weight * (e j).2.val.weight := by
  obtain ⟨hbL, huL, hvL⟩ := chart_conditions_of_coeff_ne_zero U V W hcL
  obtain ⟨hbH, huH, hvH⟩ := chart_conditions_of_coeff_ne_zero u v w hcH
  have hbL' : finiteLength W = finiteLength U + finiteLength V := by
    simpa only [coxeterLength_eq_finLength] using hbL
  have hcG : schubertCoefficient (blockSumPerm u U) (blockSumPerm v V) (blockSumPerm w W) ≠ 0 := by
    rw [schubertCoefficient_blockSum u v w U V W hbL']
    exact Nat.mul_ne_zero hcH hcL
  obtain ⟨hbG, huG, hvG⟩ := chart_conditions_of_coeff_ne_zero _ _ _ hcG
  let FL := blockWeightMap (m := n) (n := m + n) 0
    (by simpa only [Nat.zero_add] using Nat.le_add_left n m)
  let FH := blockWeightMap (m := m) (n := m + n) n (Nat.add_comm n m).le
  have hFL : StrictMono (fun v : Lex (Fin (numLower n) → ℚ) => toLex (FL (ofLex v))) :=
    fun _ _ h => blockWeightMap_strictMono_lex _ _ h
  have hFH : StrictMono (fun v : Lex (Fin (numLower m) → ℚ) => toLex (FH (ofLex v))) :=
    fun _ _ h => blockWeightMap_strictMono_lex _ _ h
  have hFLinj : Function.Injective FL := hFL.injective
  have hFHinj : Function.Injective FH := hFH.injective
  obtain ⟨chart, hChart⟩ :=
    exists_monomialSolutions_block_equiv u v w U V W huG hvG huL hvL huH hvH
  obtain ⟨lab, hlab, he, hw⟩ := exists_chartLabelMap_of_lex _ _ _ hbG huG hvG _
    linearIndependent_stdWeight isStrictMonge_stdWeight
  obtain ⟨low, hlow, heL, hwL⟩ := exists_chartLabelMap_of_lex U V W hbL huL hvL (FL ∘ stdWeight)
    (linearIndependent_stdWeight.map' FL (LinearMap.ker_eq_bot.mpr hFLinj))
    (isStrictMonge_map_weights FL hFL isStrictMonge_stdWeight)
  obtain ⟨high, hhigh, heH, hwH⟩ := exists_chartLabelMap_of_lex u v w hbH huH hvH (FH ∘ stdWeight)
    (linearIndependent_stdWeight.map' FH (LinearMap.ker_eq_bot.mpr hFHinj))
    (isStrictMonge_map_weights FH hFH isStrictMonge_stdWeight)
  have hCompat q r : lab q = lab r ↔
      low (chart q).1 = low (chart r).1 ∧ high (chart q).2 = high (chart r).2 :=
    (he q r).trans ((hChart q r).trans (and_congr (heL _ _).symm (heH _ _).symm))
  obtain ⟨e, -, hFib⟩ :=
    exists_labelPairEquiv_of_chartProduct chart lab low high hlab hlow hhigh hCompat
  obtain ⟨eL, hL⟩ := finsetSubtypeEquiv
    (consistentLabels_map_weights (a := Fin.revPerm * U) (a' := Fin.revPerm * V)
      (z := Fin.revPerm * W) FL hFL (stdWeight (n := n)))
  obtain ⟨eH, hH⟩ := finsetSubtypeEquiv
    (consistentLabels_map_weights (a := Fin.revPerm * u) (a' := Fin.revPerm * v)
      (z := Fin.revPerm * w) FH hFH (stdWeight (n := m)))
  refine ⟨e.trans (Equiv.prodCongr eL eH), fun j => ?_⟩
  change j.val.weight = (eL (e j).1).val.weight * (eH (e j).2).val.weight
  rw [hL, hH, ← hw j, hFib, hwL, hwH]

end Counting
