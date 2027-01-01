module

public import SchubertCounting.Paper.CountingRankTraceConclusion
public import SchubertCounting.Paper.CountingResidueComplexFormula
public import SchubertCounting.SchubertIntersections.PolynomialCoefficients
public import SchubertCounting.BruhatIntervals.Permutations.RankCriterion

/-!
# Exhaustion by two labels in the rank-fourteen example

The numerical recurrence bounds the sum of weights. Two consistent labels
of weights two and one exhaust this sum because every label has positive weight.
-/

@[expose] public section

namespace Counting.RankExample

open BruhatIntervals.TypeA SchubertIntersections
open scoped BigOperators

local notation "a" => Fin.revPerm * exampleU
local notation "a'" => Fin.revPerm * exampleV
local notation "z" => exampleZ

/-- The length balance for the rank-fourteen permutations. -/
theorem example_balanced :
    (permutationCoxeterSystem 14).length exampleW =
      (permutationCoxeterSystem 14).length exampleU +
        (permutationCoxeterSystem 14).length exampleV := by
  simp only [coxeterLength_eq_sum]
  decide +kernel

/-- Both input permutations lie below the output in Bruhat order. -/
theorem example_bruhat :
    (permutationCoxeterSystem 14).BruhatLE exampleU exampleW ∧
      (permutationCoxeterSystem 14).BruhatLE exampleV exampleW := by
  rw [permutation_bruhat_iff_ranks, permutation_bruhat_iff_ranks]
  decide +kernel

/-- The generic intersection count of the rank-fourteen example is three. -/
theorem example_schubert_count : schubertCoefficient exampleU exampleV exampleW = 3 := by
  have h : (schubertCoefficient exampleU exampleV exampleW : ℤ) = 3 :=
    (schubertCoefficient_eq_structureConst exampleU exampleV exampleW).trans
      Trace.example_monk_count
  exact_mod_cast h

/-- The sum of the consistent label weights of the example is three. -/
theorem example_formula_sum {b : ℕ} (ω : LowerPos 14 → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω) :
    formulaSum a a' z ω = 3 := by
  have h := schubertCoefficient_eq_residueFormulaSum exampleU exampleV exampleW
    example_balanced example_bruhat.1 example_bruhat.2 ω hω hm
  exact h.symm.trans example_schubert_count

private theorem eq_pair_of_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (weight : α → ℕ) (hpos : ∀ L ∈ S, 0 < weight L)
    (hsum : (∑ L ∈ S, weight L) = 3) {p q : α} (hp : p ∈ S) (hq : q ∈ S)
    (hpw : weight p = 2) (hqw : weight q = 1) : S = {p, q} := by
  have hne : p ≠ q := by
    intro he
    rw [he, hqw] at hpw
    omega
  have hpair : ({p, q} : Finset α) ⊆ S := by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact hp
    · exact hq
  have hpairSum : (∑ L ∈ ({p, q} : Finset α), weight L) = 3 := by
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne), Finset.sum_singleton,
      hpw, hqw]
  refine Finset.Subset.antisymm (fun L hL => ?_) hpair
  by_contra hb
  have hmore : insert L ({p, q} : Finset α) ⊆ S := Finset.insert_subset_iff.mpr ⟨hL, hpair⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hmore (fun K _ _ => Nat.zero_le (weight K))
  rw [Finset.sum_insert hb, hpairSum, hsum] at hle
  have hLp := hpos L hL
  omega

open Classical in
/-- Two positive-weight consistent labels exhaust a total equal to their combined weight. -/
theorem consistentLabels_eq_pair_of_sum_three {n b : ℕ}
    (uA uB low : Equiv.Perm (Fin n)) (ω : LowerPos n → Fin b → ℚ)
    {L₁ L₂ : Label n (numParams uA uB low)} (hsum : formulaSum uA uB low ω = 3)
    (h₁ : L₁ ∈ consistentLabels uA uB low ω) (h₂ : L₂ ∈ consistentLabels uA uB low ω)
    (hweight₁ : L₁.weight = 2) (hweight₂ : L₂.weight = 1) :
    consistentLabels uA uB low ω = {L₁, L₂} := by
  have hPos : ∀ L ∈ consistentLabels uA uB low ω, 0 < L.weight := by
    intro L hL
    have hl := ((mem_consistentLabels uA uB low ω).mp hL).1.det_ne
    exact Int.natAbs_pos.2 hl
  exact eq_pair_of_sum _ Label.weight hPos hsum h₁ h₂ hweight₁ hweight₂

end Counting.RankExample
