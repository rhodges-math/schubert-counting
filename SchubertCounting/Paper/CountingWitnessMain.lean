module

public import SchubertCounting.Paper.CountingWitnessTheorem
public import SchubertCounting.Paper.CountingInputCodeHard
public import SchubertCounting.Paper.CountingAnchorPencilAdmissibility

/-!
# Theorem 1.1 and Corollary 1.2

Theorem 6.16, for the basis (6.18) of Construction 6.17, gives a deterministic polynomial-time
procedure deciding consistency of labels (`consistency_mem_P`). With it, the verifier of §6.4
proves Theorem 1.1 (`exists_verifier`, `schubert_mem_sharpP`) for `Schubert` on the encoding of
§6.4 (`Counting.schubertCat`). With the hardness result of [HY26], transferred to this encoding
by a polynomial-time parsimonious translation (`Counting.schubertCat_metricHard`),
Corollary 1.2 follows (`schubert_metricComplete`).
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings Sandwich LinearProgramming RelativizedClasses BruhatIntervals.TypeA

/-- **Theorem 6.16** (in the form used in §6.4, for the basis (6.18)): consistency of a label is
decided in deterministic polynomial time. -/
theorem consistency_mem_P : ConsistencyInP :=
  AnchorPencil.consistencyInP_anchorPencil

/-- **Theorem 1.1.** There is a deterministic polynomial-time verifier `V` such that for every
balanced triple `(u, v; w) ∈ S_n^3` with `u ≤ w` and `v ≤ w` the accepting witnesses on its
encoding `x` are precisely the encodings of §6.4 of the pairs `(L, j)`, where `L = (P, 𝓔)` is a
consistent label for the basis (6.18) and `j ∈ {1, …, |det 𝓔|}`; distinct pairs have distinct
encodings, all of the length `p_wit(|x|)`; every other input has no accepting witness; and the
number of accepted witnesses of length `p_wit(|x|)` is `Schubert(x)`. -/
theorem exists_verifier : ∃ V : Language, V ∈ P ∧
    (∀ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 0 < n → Admissible u v w →
      (∀ η, pair (entryCode u v w) η ∈ V ↔ ∃ L ∈ consLabels u v w,
        ∃ j ∈ Finset.Icc 1 L.weight,
          η = witnessString (witPoly.eval (entryCode u v w).length) L j) ∧
      (∀ L ∈ consLabels u v w, ∀ j ∈ Finset.Icc 1 L.weight,
        (witnessString (witPoly.eval (entryCode u v w).length) L j).length =
          witPoly.eval (entryCode u v w).length) ∧
      ∀ L₁ ∈ consLabels u v w, ∀ L₂ ∈ consLabels u v w, ∀ a b : ℕ,
        witnessString (witPoly.eval (entryCode u v w).length) L₁ a =
          witnessString (witPoly.eval (entryCode u v w).length) L₂ b → L₁ = L₂ ∧ a = b) ∧
    (∀ x : List Bool, (¬ ∃ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 0 < n ∧
      x = entryCode u v w ∧ Admissible u v w) → ∀ η, pair x η ∉ V) ∧
    ∀ x, schubertCat x = witnessCount V (witPoly.eval x.length) x := by
  obtain ⟨test, htest, hspec⟩ := consistency_mem_P
  exact ⟨verifier test, verifier_spec htest hspec⟩

/-- **Theorem 1.1:** `Schubert ∈ #P`, on the encoding of §6.4. -/
theorem schubert_mem_sharpP : schubertCat ∈ SharpP := by
  obtain ⟨test, htest, hspec⟩ := consistency_mem_P
  exact schubert_mem_sharpP_of htest hspec

/-- **Corollary 1.2.** `Schubert`, on the encoding of §6.4, is `#P`-complete under
polynomial-time metric reductions. -/
theorem schubert_metricComplete : MetricSharpPComplete schubertCat :=
  ⟨schubert_mem_sharpP, schubertCat_metricHard⟩

end Counting.Witness
