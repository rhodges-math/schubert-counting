module

public import SchubertCounting.SchubertHardness.SATCountingMetric
public import SchubertCounting.Permanents.SharpPThreeCNF
public import SchubertCounting.RelativizedClasses.MetricComposition

/-!
# `#P`-hardness of `Schubert` on the encoding of [HY26] (§1.1)

The result of [HY26] cited in §1.1. Every function in `#P` reduces parsimoniously to counting
satisfying assignments of 3-CNF formulas (the parsimonious Cook–Levin construction,
`Permanents.sharpP_parsimonious_threeCNF`), which reduces to `Schubert`, on the encoding of
[HY26] with the code of `n` in front, by a polynomial-time metric reduction
(`Sandwich.satCountingMetricReduction`). The transfer to the encoding of §6.4 is
`Counting.schubertCat_metricHard`.
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich RelativizedClasses

/-- **`#P`-hardness of `Schubert`** under polynomial-time metric reductions ([HY26]). -/
theorem schubert_metricHard : MetricSharpPHard schubert := by
  intro f hf
  obtain ⟨q, hq, hthree⟩ := Permanents.sharpP_parsimonious_threeCNF hf
  have hc x : Permanents.threeCNFCount (q x) = f x := by
    obtain ⟨N, F, hcode, hv, hF, hcount⟩ := hthree x
    rw [hcode, Permanents.threeCNFCount_code N F hv hF, hcount]
  exact MetricReduces.trans ⟨MetricReduction.single q hq hc⟩ ⟨satCountingMetricReduction⟩

end Counting
