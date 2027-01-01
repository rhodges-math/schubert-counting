module

public import SchubertCounting.Paper.CountingRankLabelCodes
public import SchubertCounting.Paper.CountingRankFirstRows
public import SchubertCounting.Paper.CountingRankSecondRows

/-! # Register readback of each appendix output profile -/

@[expose] public section

namespace Counting.RankExample

/-- The registered outputs are numbered consecutively in their position order. -/
theorem exampleOutputs_zipIdx :
    exampleOutputs.zipIdx =
      List.ofFn (fun i : Fin 105 => (exampleOutputs[i.val]?.getD 0, i.val)) := by
  apply List.ext_getElem
  · rw [List.length_zipIdx, example_update_counts.2.2.2, List.length_ofFn]
  · intro i h₁ h₂
    have hi : i < exampleOutputs.length := by simpa only [List.length_zipIdx] using h₁
    rw [List.getElem_zipIdx, List.getElem_ofFn, List.getElem?_eq_getElem hi, Option.getD_some,
      Nat.zero_add]

/-- The registered output and its position occur together in the numbered output list. -/
theorem exampleOutput_mem_zipIdx (i : Fin 105) :
    (exampleOutputs[i.val]?.getD 0, i.val) ∈ exampleOutputs.zipIdx := by
  rw [exampleOutputs_zipIdx]
  exact List.mem_ofFn.2 ⟨i, rfl⟩

private theorem walk_valid (second : Bool) : walkChecks second = true := by
  cases second
  · exact first_walk_valid
  · exact second_walk_valid

attribute [local irreducible] pathProfiles exampleOutputs

/-- The output profile is present in the traversed register, so reading it
never uses the fallback value of the total data function. -/
theorem exampleOutputProfile_lookup (second : Bool) (i : Fin 105) :
    ((pathProfiles second).getD #[])[exampleOutputs[i.val]?.getD 0]?.join =
      some (exampleOutputProfile second i) := by
  let v := exampleOutputs[i.val]?.getD 0
  have hm : (v, i.val) ∈ exampleOutputs.zipIdx := exampleOutput_mem_zipIdx i
  have h := walk_valid second
  cases hp : pathProfiles second with
  | none =>
    unfold walkChecks at h
    rw [hp] at h
    cases h
  | some profiles =>
    unfold walkChecks at h
    rw [hp, Bool.and_eq_true] at h
    have ht := List.all_eq_true.1 h.2 _ hm
    cases hr : profiles[v]?.join with
    | none =>
      change (match profiles[v]?.join with
        | none => false
        | some profile => decide (profile.root ≤ i.val)) = true at ht
      simp [hr] at ht
    | some p =>
      change profiles[v]?.join = some (exampleOutputProfile second i)
      rw [hr]
      have hP : exampleOutputProfile second i = p := by
        unfold exampleOutputProfile
        rw [hp]
        change (profiles[v]?.join).getD _ = p
        rw [hr]
        rfl
      rw [hP]

end Counting.RankExample
