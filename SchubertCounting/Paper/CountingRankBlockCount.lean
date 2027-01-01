module

public import SchubertCounting.Paper.CountingBlockCoefficient
public import SchubertCounting.Paper.CountingRankExhaustion

/-! # Independent Schubert count for the repeated rank-fourteen example -/

@[expose] public section

namespace Counting.RankExample

open FinitaryPerm SchubertIntersections

/-- The Schubert coefficient of the direct sum of `k` copies of the
rank-fourteen triple is `3 ^ k`. -/
theorem example_repeated_schubert_count (k : ℕ) :
    schubertCoefficient (repeatBlockPerm exampleU k) (repeatBlockPerm exampleV k)
      (repeatBlockPerm exampleW k) = 3 ^ k := by
  have hbal : finiteLength exampleW = finiteLength exampleU + finiteLength exampleV := by
    by_contra h
    have h₀ := schubertCoefficient_of_not_balanced exampleU exampleV exampleW h
    rw [example_schubert_count] at h₀
    omega
  rw [schubertCoefficient_repeatBlockPerm exampleU exampleV exampleW hbal k, example_schubert_count]

end Counting.RankExample
