module

public import SchubertCounting.Paper.CountingRankSevenTrace
public import SchubertCounting.Paper.CountingRankSevenChart
public import SchubertCounting.Paper.CountingBlockPerm
public import SchubertCounting.SchubertIntersections.PolynomialCoefficients

/-!
# The Schubert coefficient of the rank-seven triple of Remark 5.26

Padding by the identity of rank seven does not change the finitary permutations, so the
rank-fourteen Monk recurrence computes `c_{u,v}^w = 3`.
-/

@[expose] public section

namespace Counting.RankSeven

open RankExample RankExample.Trace FinitaryPerm SchubertIntersections

/-- A rank-seven permutation padded by the identity to rank fourteen. -/
def padSeven (u : Equiv.Perm (Fin 7)) : Permutation 14 :=
  blockSumPerm u (1 : Equiv.Perm (Fin 7))

private theorem ofFinite_pad (u : Equiv.Perm (Fin 7)) : ofFinite 14 (padSeven u) = ofFinite 7 u :=
  (ofFinite_blockSumPerm u 1).trans (by rw [ofFinite_one, shiftBlockPerm_one, mul_one])

private theorem pad_words :
    permWord (padSeven sevenU) = sevenTraceEnds.1 ∧
      permWord (padSeven sevenV) = sevenTraceEnds.2.1 ∧
        permWord (padSeven sevenW) = sevenTraceEnds.2.2 := by
  decide +kernel

/-- **The Schubert coefficient of Remark 5.26**: `c_{u,v}^w = 3` for
`(u, v; w) = (2154376, 1432765; 4571263)`. -/
theorem seven_schubertCoefficient : schubertCoefficient sevenU sevenV sevenW = 3 := by
  have hspan : CheckedSpan sevenTrace (permWord (padSeven sevenW)) 0 189 := by
    rw [pad_words.2.2]
    exact sevenTrace_span₀.append (sevenTrace_span₁.append sevenTrace_span₂)
  have hs := rowSound_of_span hspan (show 188 < 189 by decide)
  have hc := hs (padSeven sevenU) (padSeven sevenV)
    (pad_words.1.trans sevenTrace_top.1.symm) (pad_words.2.1.trans sevenTrace_top.2.1.symm)
  rw [sevenTrace_top.2.2, coefficient, ofFinite_pad, ofFinite_pad, ofFinite_pad] at hc
  have h : (schubertCoefficient sevenU sevenV sevenW : ℤ) = 3 :=
    (schubertCoefficient_eq_structureConst sevenU sevenV sevenW).trans hc.symm
  exact_mod_cast h

end Counting.RankSeven
