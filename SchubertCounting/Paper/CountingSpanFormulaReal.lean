module

public import SchubertCounting.Paper.CountingSpanRealFormula
public import SchubertCounting.Paper.CountingSpanRealRecovered
public import SchubertCounting.Paper.CountingSpanChartValueSpan
public import SchubertCounting.Paper.CountingFormulaBruhat

/-! # The Schubert formula via the real-valued geometric generic fiber -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix SchubertIntersections

variable {n b : ℕ}

/-- The formula from the real-valued generic chart count and the finite comparison
with the original lexicographic weights. -/
theorem schubertCoefficient_eq_formulaSum_real (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω) :
    schubertCoefficient u v w =
      formulaSum (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω := by
  classical
  let a := Fin.revPerm * u
  let a' := Fin.revPerm * v
  let z := Fin.revPerm * w
  let T := geometricGenericTarget n
  have ha : (permutationCoxeterSystem n).BruhatLE z a := bruhatLE_rev_mul_iff.mpr hu
  have ha' : (permutationCoxeterSystem n).BruhatLE z a' := bruhatLE_rev_mul_iff.mpr hv
  have hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n :=
    card_allowedPos_add_numParams u v w hbal ha ha'
  obtain ⟨δ, -, hδ, hM, hCompat, hCompare⟩ :=
    exists_realLabelPriority (a := a) (a' := a') (z := z) ω hm
  let Ω := realPriority δ b ∘ ω
  let ν := geometricGenericValuation Ω
  have hInd : LinearIndependent ℚ Ω :=
    hω.map' _ (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  have hCount := geometricGenericTarget_pairCount u v w hbal ha ha' hInd hM
  have hf : Finite {x // ChartSolution a a' z T x} :=
    finite_chartSolution_of_solutionClasses ha ha' hCount.1
  have hTarget : (fun e : LowerPos n => val0 ν (T e.row e.col)) = Ω :=
    geometricGenericValuation_target_val0 Ω
  have hT (i j : Fin n) (hij : i < j) : T i j = 0 := geometricGenericTarget_lower hij
  have hTn (i j : Fin n) (hij : j ≤ i) : T i j ≠ 0 := geometricGenericTarget_ne_zero hij
  have hRes := geometricGeneric_complexResidue Ω hInd
  have hCand (L) (hL : L ∈ consistentLabels a a' z ω) :
      L ∈ labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z)) :=
    mem_labelCandidates ((mem_consistentLabels a a' z ω).mp hL).1.row_bound
  have hRec (x : Fin (numParams a a' z) → GenericTargetClosure n) (hx : ChartSolution a a' z T x) :
      ∃! L, L ∈ consistentLabels a a' z ω ∧
        ∀ i, val0 ν (x i) = realPriority δ b (L.values ω i) := by
    have hI : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)) :=
      hTarget.symm ▸ hInd
    obtain ⟨hXi, hXspan⟩ := chartSolution_valueSpan ν (AddMonoidHom.id ℝ)
      hbal ha ha' hT hTn (hTarget.symm ▸ hM) hI hx
    obtain ⟨hn, s, hs⟩ := (chartSolution_iff ha ha' hT (fun i => hTn i i le_rfl)).mp hx
    let S : RealValuedSolution (a := a) (a' := a') (z := z) ν Ω :=
      ⟨T, x, s, hRes, fun e => hTn _ _ e.property, congrFun hTarget, hn, hXi, hs⟩
    have hS : Set.range S.W ⊆ Submodule.span ℚ (Set.range Ω) := by
      change Set.range (fun i => val0 ν (x i)) ⊆ _
      rw [← hTarget]
      exact hXspan
    exact S.existsUnique_realLabel hδ hω hdim hS hCompat
  calc
    schubertCoefficient u v w = Nat.card {x // ChartSolution a a' z T x} :=
      (card_chartSolution ha ha' hCount).symm
    _ = formulaSum a a' z ω :=
      genericTarget_card_eq_formulaSum ha ha' hf ω hω hδ
        (fun L hL => (hCompat L (hCand L hL)).mpr ((mem_consistentLabels a a' z ω).mp hL).2)
        (fun L hL => hCompare L (hCand L hL)) hRec

end Counting
