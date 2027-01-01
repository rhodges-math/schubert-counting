module

public import SchubertCounting.Paper.CountingIncidenceSchedule

/-!
# Letters in the incidence update schedule

Each update uses the letter of its Deodhar parameter, independent of the
number of coordinates changed by the corresponding shear.
-/

@[expose] public section

namespace Counting.Incidence

variable {n : ℕ}

private theorem chartStep_parameter_lt {a z : Equiv.Perm (Fin n)}
    {st : Fin n × Fin n × ℕ} (h : st ∈ chartSteps a z) :
    st.2.2 < paramCount a z := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  have hv := invSteps_idx 1 (insertionWord a) (scanChoices a z) i.val i.isLt
  change ((chartSteps a z).get i).2.2 = (chartSteps a z).length - 1 - i.val at hv
  have hi := i.isLt
  rw [← chartSteps_length a z, hv]
  omega

private theorem parameter_of_row {st : Fin n × Fin n × ℕ}
    {c : Change n} (h : c ∈ rowChanges st) : c.parameter = .inl st.2.2 := by
  unfold rowChanges at h
  obtain ⟨_, _, he⟩ := List.mem_filterMap.mp h
  split_ifs at he
  cases he
  rfl

private theorem parameter_of_column {st : Fin n × Fin n × ℕ}
    {c : Change n} (h : c ∈ columnChanges st) : c.parameter = .inr st.2.2 := by
  unfold columnChanges at h
  obtain ⟨_, _, he⟩ := List.mem_filterMap.mp h
  split_ifs at he
  cases he
  rfl

/-- The parameter index of a scheduled update is in the range of its chart. -/
theorem parameter_lt {a a' z : Equiv.Perm (Fin n)} {c : Change n}
    (hc : c ∈ schedule a a' z) :
    c.parameter.elim (· < paramCount a z) (· < paramCount a' z) := by
  rw [schedule, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨st, ht, hs⟩ := List.mem_flatMap.mp hc
    rw [parameter_of_column hs]
    exact chartStep_parameter_lt ht
  · obtain ⟨st, ht, hs⟩ := List.mem_flatMap.mp hc
    rw [parameter_of_row hs]
    exact chartStep_parameter_lt ht

/-- The two groups of letters labelled by the parameters in the two charts. -/
abbrev ChartLetter (a a' z : Equiv.Perm (Fin n)) :=
  Fin (paramCount a z) ⊕ Fin (paramCount a' z)

/-- The letter used in a coordinate update. -/
def scheduleLetter (a a' z : Equiv.Perm (Fin n)) (i : Fin (schedule a a' z).length) :
    ChartLetter a a' z :=
  let c := (schedule a a' z).get i
  have hp := parameter_lt (List.get_mem (schedule a a' z) i)
  match he : c.parameter with
  | .inl j => .inl ⟨j, by simpa only [c, he, Sum.elim_inl] using hp⟩
  | .inr j => .inr ⟨j, by simpa only [c, he, Sum.elim_inr] using hp⟩

/-- In the update equation, the letter has negative sign for a row update
and positive sign for an inverse column update. -/
def Change.equationSign {R : Type*} [Ring R] (c : Change n) : R :=
  c.parameter.elim (fun _ => -1) (fun _ => 1)

/-- Evaluating the signed letter gives the coefficient of the source variable. -/
theorem equationSign_mul_letter {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (a a' z : Equiv.Perm (Fin n))
    (x : Fin (paramCount a z) → S) (y : Fin (paramCount a' z) → S)
    (i : Fin (schedule a a' z).length) :
    φ ((schedule a a' z).get i).equationSign * (Sum.elim x y (scheduleLetter a a' z i)) =
      -((schedule a a' z).get i).coefficient (extendParams x) (extendParams y) := by
  unfold scheduleLetter
  dsimp only
  split <;> rename_i j hj
  · have hp : j < paramCount a z := by
      simpa only [hj, Sum.elim_inl] using parameter_lt (List.get_mem (schedule a a' z) i)
    have he : (schedule a a' z)[i.val].parameter = .inl j := hj
    simp [Change.equationSign, Change.coefficient, he, extendParams, hp]
  · have hp : j < paramCount a' z := by
      simpa only [hj, Sum.elim_inr] using parameter_lt (List.get_mem (schedule a a' z) i)
    have he : (schedule a a' z)[i.val].parameter = .inr j := hj
    simp [Change.equationSign, Change.coefficient, he, extendParams, hp]

end Counting.Incidence
