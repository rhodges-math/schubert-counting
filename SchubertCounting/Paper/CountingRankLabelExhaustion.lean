module

public import SchubertCounting.Paper.CountingRankLabels
public import SchubertCounting.Paper.CountingRankExhaustion

/-! # Exhaustion by the two concrete Appendix labels -/

@[expose] public section

namespace Counting.RankExample

attribute [local irreducible] exampleU exampleV exampleZ exampleLabel numParams
attribute [local irreducible] IsConsistent consistentLabels

open Classical in
/-- Once the two concrete labels pass consistency, their weights exhaust
the rank-fourteen count. -/
theorem example_consistentLabels_eq
    (hFirst : IsConsistent (Fin.revPerm * exampleU) (Fin.revPerm * exampleV)
      exampleZ stdWeight (exampleLabel false))
    (hSecond : IsConsistent (Fin.revPerm * exampleU) (Fin.revPerm * exampleV)
      exampleZ stdWeight (exampleLabel true)) :
    consistentLabels (Fin.revPerm * exampleU) (Fin.revPerm * exampleV) exampleZ stdWeight =
      {exampleLabel false, exampleLabel true} := by
  have hTotal := example_formula_sum (stdWeight (n := 14))
    linearIndependent_stdWeight isStrictMonge_stdWeight
  refine consistentLabels_eq_pair_of_sum_three (Fin.revPerm * exampleU) (Fin.revPerm * exampleV)
    exampleZ (stdWeight (n := 14)) (L₁ := exampleLabel false) (L₂ := exampleLabel true)
    hTotal ?_ ?_ exampleLabel_weight_pair.1 exampleLabel_weight_pair.2
  · exact (mem_consistentLabels _ _ _ _).mpr ⟨exampleLabel_isLabel false, hFirst⟩
  · exact (mem_consistentLabels _ _ _ _).mpr ⟨exampleLabel_isLabel true, hSecond⟩

end Counting.RankExample
