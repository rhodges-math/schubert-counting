module

public import SchubertCounting.Paper.CountingInputCode
public import SchubertCounting.Paper.CountingHardness

/-!
# `#P`-hardness of `Schubert` on the encoding of §6.4

The hardness result of [HY26] (`Counting.schubert_metricHard`) is for the encoding of [HY26],
which writes the code of `n` in front of the entries. It transfers to the encoding of §6.4 by a
polynomial-time parsimonious translation (`catCode`): a valid encoding of [HY26] goes to the
encoding of §6.4 of the same triple, obtained by dropping the code of `n`, and every other
string goes to the empty string, where both functions vanish (`schubertCat_catCode`). Hence
`Schubert` is `#P`-hard under polynomial-time metric reductions on the encoding of §6.4
(`schubertCat_metricHard`).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich RelativizedClasses

open Classical in
/-- **The translation from the encoding of [HY26]**: a valid encoding of a triple with the code
of `n` removed; the empty string for every other string. -/
noncomputable def catCode (y : List Bool) : List Bool :=
  if PaperTripleValid y then positiveRemainder y else []

/-- The empty string does not encode a permutation triple. -/
theorem not_isTripleCode_nil : ¬ IsTripleCode [] := by
  rintro ⟨n, hn, u, v, w, h⟩
  have := three_mul_le_length u v w
  rw [← h] at this
  simp only [List.length_nil] at this
  omega

/-- **The translation is parsimonious**: `Schubert` at `catCode y` is the value of the function
of [HY26] at `y`. -/
theorem schubertCat_catCode (y : List Bool) : schubertCat (catCode y) = schubert y := by
  by_cases h : PaperTripleValid y
  · have hv : ValidPermutationTriple (icode y) := validPermutationTriple_translation h
    have he := congrArg positiveRemainder (eq_tripleCode hv)
    rw [positiveRemainder_tripleCode] at he
    rw [catCode, ite_eq_left h, he, schubertCat_entryCode (rk_pos hv), schubert_eq_perm hv]
  · rw [catCode, ite_eq_right h, schubertCat_of_not not_isTripleCode_nil, schubert_of_invalid h]

/-- The translation is polynomial-time. -/
theorem catCode_mem_FP : catCode ∈ FP := by
  classical
  exact FPPred.ite_mem_FP paperTripleValid_fpPred (positiveRemainder_mem_FP id_mem_FP)
    (constFn_mem_FP [])

/-- The function of [HY26] reduces to `Schubert` on the encoding of §6.4 by one query. -/
theorem schubert_le_schubertCat : schubert ≤ₘ schubertCat :=
  ⟨MetricReduction.single catCode catCode_mem_FP schubertCat_catCode⟩

/-- **`#P`-hardness of `Schubert`** on the encoding of §6.4 under polynomial-time metric
reductions ([HY26], with the translation `catCode`). -/
theorem schubertCat_metricHard : MetricSharpPHard schubertCat :=
  fun f hf => (schubert_metricHard f hf).trans schubert_le_schubertCat

end Counting
