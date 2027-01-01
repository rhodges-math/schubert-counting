module

public import SchubertCounting.Paper.CountingExamples
public import SchubertCounting.BruhatIntervals.Permutations.RankCriterion

/-! # A Deodhar example in `S_4` -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

/-- The permutation `2143` in the backwards scan. -/
def exDeodharGamma : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

/-- The permutation `2143` lies below `ex2A` in the Bruhat order. -/
theorem ex_deodhar_bruhat : (permutationCoxeterSystem 4).BruhatLE exDeodharGamma ex2A := by
  rw [permutation_bruhat_iff_ranks]
  decide

/-- The insertion word for `2413` starts with the lift of the word for `213`
and appends the two exchanges inserting the largest letter. The scan from
`2143` omits the last letter and reaches the identity. -/
theorem ex_deodhar_scan :
    insertionWord ex1Z = [(0 : Fin 2)] ∧
    insertionWordUpTo ex2A 3 = [(0 : Fin 3)] ∧
    insertionBlock ex2A 3 = [(2 : Fin 3), 1] ∧
    insertionWord ex2A = [(0 : Fin 3), 2, 1] ∧
    scanStep 1 (exDeodharGamma, []) = (exDeodharGamma, [false]) ∧
    scanStep 2 (exDeodharGamma, [false]) = (ex2V, [true, false]) ∧
    scanStep 0 (ex2V, [true, false]) = (1, [true, true, false]) ∧
    backwardScan (insertionWord ex2A) exDeodharGamma = (1, [true, true, false]) := by
  decide

/-- The single omitted factor at the final letter is the `41` shear.
The representative of the positive Deodhar chart is its product with
the permutation frame of `2143`. -/
theorem ex_deodhar_matrix {K : Type*} [Field K] (q : ℕ → K) :
    shearX ex2A exDeodharGamma q = shear 3 0 (q 0) ∧
      chartMatrix ex2A exDeodharGamma q = shear 3 0 (q 0) * permBlock exDeodharGamma := by
  have hw : insertionWord ex2A = [(0 : Fin 3), 2, 1] := by decide
  have hc : scanChoices ex2A exDeodharGamma = [true, true, false] := by decide
  have hs : shearX ex2A exDeodharGamma q = shear 3 0 (q 0) := by
    rw [shearX, hw, hc]
    simp only [shearList, mul_one]
    congr 1
  exact ⟨hs, (chartMatrix_eq ex_deodhar_bruhat q).trans
    (congrArg (· * permBlock exDeodharGamma) hs)⟩

/-- The nonzero parameter in the displayed Deodhar representative gives a
point of the stipulated Richardson variety. -/
theorem ex_deodhar_torus {K : Type*} [Field K] (t : Kˣ) :
    InRichardson ex2A exDeodharGamma (shear 3 0 (t : K) * permBlock exDeodharGamma) := by
  rw [← (ex_deodhar_matrix (fun _ => (t : K))).2]
  exact inRichardson_chartMatrix ex_deodhar_bruhat (fun _ => t.isUnit)

end Counting
