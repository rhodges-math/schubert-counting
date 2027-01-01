module

public import SchubertCounting.RelativizedClasses.Metric

/-! # Composition of metric reductions

The composite makes the second query on the first query. Its postprocessor first recovers the
intermediate answer and then applies the first reduction's postprocessor.
-/

@[expose] public section

namespace RelativizedClasses

open Complexity

/-- Compose two one-query reductions, retaining the original input for both postprocessors. -/
def MetricReduction.comp {f g h : List Bool → ℕ}
    (r : MetricReduction f g) (s : MetricReduction g h) : MetricReduction f h where
  query := s.query ∘ r.query
  finish := fun wire => r.finish (pair (pairFst wire)
    (s.finish (pair (r.query (pairFst wire)) (pairSnd wire))))
  query_mem_FP := mem_FP_comp r.query_mem_FP s.query_mem_FP
  finish_mem_FP := mem_FP_comp (mem_FP_pair pairFst_mem_FP
    (mem_FP_comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP r.query_mem_FP) pairSnd_mem_FP)
      s.finish_mem_FP)) r.finish_mem_FP
  correct x := by
    simp only [pairFst_pair, pairSnd_pair, Function.comp_apply]
    rw [s.correct, r.correct]

/-- Metric reducibility is transitive. -/
theorem MetricReduces.trans {f g h : List Bool → ℕ}
    (hfg : f ≤ₘ g) (hgh : g ≤ₘ h) : f ≤ₘ h := by
  obtain ⟨r⟩ := hfg
  obtain ⟨s⟩ := hgh
  exact ⟨r.comp s⟩

end RelativizedClasses
