module

public import SchubertCounting.Paper.CountingIncidenceSchedule
public import SchubertCounting.Paper.CountingFormulaDimension
public import SchubertCounting.BruhatIntervals.Permutations.RankCriterion

/-!
# The rank-seven triple of Remark 5.26

The triple `w = (2154376, 1432765; 4571263)`, written with zero-based values. The charts of the
longest translates `a = w₀u`, `a' = w₀v` at `z = w₀w` have six and five recorded shears, and
the space `𝒮` has seventeen allowed positions.
-/

@[expose] public section

namespace Counting.RankSeven

open BruhatIntervals.TypeA

/-- The first input permutation `u = 2154376` of Remark 5.26 (zero-based values). -/
def sevenU : Equiv.Perm (Fin 7) :=
  ⟨![1, 0, 4, 3, 2, 6, 5], ![1, 0, 4, 3, 2, 6, 5], by decide, by decide⟩

/-- The second input permutation `v = 1432765` of Remark 5.26 (zero-based values). -/
def sevenV : Equiv.Perm (Fin 7) :=
  ⟨![0, 3, 2, 1, 6, 5, 4], ![0, 3, 2, 1, 6, 5, 4], by decide, by decide⟩

/-- The output permutation `w = 4571263` of Remark 5.26 (zero-based values). -/
def sevenW : Equiv.Perm (Fin 7) :=
  ⟨![3, 4, 6, 0, 1, 5, 2], ![3, 4, 6, 0, 1, 5, 2], by decide, by decide⟩

/-- The translate `a = w₀u` of the first input. -/
abbrev sevenA : Equiv.Perm (Fin 7) := Fin.revPerm * sevenU

/-- The translate `a' = w₀v` of the second input. -/
abbrev sevenB : Equiv.Perm (Fin 7) := Fin.revPerm * sevenV

/-- The translate `z = w₀w` of the output. -/
abbrev sevenZ : Equiv.Perm (Fin 7) := Fin.revPerm * sevenW

/-- The recorded shears `(row, column, parameter)` of the first chart. -/
theorem seven_left_steps :
    chartSteps sevenA sevenZ =
      [(6, 2, 5), (5, 3, 4), (4, 3, 3), (3, 2, 2), (1, 0, 1), (2, 1, 0)] := by
  decide +kernel

/-- The recorded shears `(row, column, parameter)` of the second chart. -/
theorem seven_right_steps :
    chartSteps sevenB sevenZ = [(6, 3, 4), (5, 3, 3), (3, 0, 2), (4, 3, 1), (3, 2, 0)] := by
  decide +kernel

/-- The first chart has six parameters. -/
theorem seven_paramCount_left : paramCount sevenA sevenZ = 6 := by
  rw [← Incidence.chartSteps_length, seven_left_steps]
  rfl

/-- The second chart has five parameters. -/
theorem seven_paramCount_right : paramCount sevenB sevenZ = 5 := by
  rw [← Incidence.chartSteps_length, seven_right_steps]
  rfl

/-- The space `𝒮` has seventeen allowed positions. -/
theorem seven_card_allowedPos : Fintype.card (AllowedPos sevenZ) = 17 := by
  rw [card_allowedPos, coxeterLength_eq_sum]
  decide +kernel

/-- The triple is balanced: `ℓ(w) = ℓ(u) + ℓ(v)`. -/
theorem seven_balanced :
    (permutationCoxeterSystem 7).length sevenW =
      (permutationCoxeterSystem 7).length sevenU + (permutationCoxeterSystem 7).length sevenV := by
  simp only [coxeterLength_eq_sum]
  decide +kernel

/-- Both inputs lie below the output in Bruhat order. -/
theorem seven_bruhat :
    (permutationCoxeterSystem 7).BruhatLE sevenU sevenW ∧
      (permutationCoxeterSystem 7).BruhatLE sevenV sevenW := by
  rw [permutation_bruhat_iff_ranks, permutation_bruhat_iff_ranks]
  decide +kernel

end Counting.RankSeven
