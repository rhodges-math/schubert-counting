module

public import SchubertCounting.Paper.CountingIncidenceState

/-!
# Coordinate changes of an elementary shear

Every coordinate update of a shear uses an unchanged supplying row or column.
The scheduled single-coordinate changes therefore give the simultaneous
action of the shear.
-/

@[expose] public section

namespace Counting.Incidence

variable {n : ℕ} {R : Type*} [Ring R]

private theorem sum_map_filterMap {α β A : Type*} [AddMonoid A]
    (L : List α) (f : α → Option β) (w : β → A) :
    ((L.filterMap f).map w).sum = (L.map fun a => (f a).elim 0 w).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : f a <;> simp [h, ih]

private theorem sum_map_zero {α A : Type*} [AddMonoid A]
    (L : List α) (w : α → A) (h : ∀ a ∈ L, w a = 0) : (L.map w).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), add_zero]

private theorem sum_map_at {α A : Type*} [AddMonoid A]
    (L : List α) (w : α → A) (a : α) (hn : L.Nodup) (ha : a ∈ L)
    (h : ∀ b ∈ L, b ≠ a → w b = 0) : (L.map w).sum = w a := by
  induction L with
  | nil => cases ha
  | cons b L ih =>
    obtain ⟨hb, hnd⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases he : b = a
    · subst b
      rw [sum_map_zero L w (fun c hc => h c (List.mem_cons_of_mem _ hc)
        (fun hca => hb (hca ▸ hc))), add_zero]
    · have hmem : a ∈ L := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      rw [h b List.mem_cons_self he,
        ih hnd hmem (fun c hc => h c (List.mem_cons_of_mem _ hc)), zero_add]

private theorem rowChanges_rows {s : Fin n × Fin n × ℕ} {c : Change n}
    (hc : c ∈ rowChanges s) : c.source.row = s.2.1 ∧ c.target.row = s.1 := by
  unfold rowChanges at hc
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hc
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem columnChanges_cols {s : Fin n × Fin n × ℕ} {c : Change n}
    (hc : c ∈ columnChanges s) : c.source.col = s.1 ∧ c.target.col = s.2.1 := by
  unfold columnChanges at hc
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hc
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

/-- All changes of a row shear add the same multiple of the supplying row. -/
theorem apply_rowChanges (s : Fin n × Fin n × ℕ) (hs : s.2.1 < s.1)
    (x y : ℕ → R) (v : LowerPos n → R) (e : LowerPos n) :
    applyChanges (rowChanges s) x y v e =
      v e + if h : e.row = s.1 ∧ e.col ≤ s.2.1 then
        x s.2.2 * v (LowerPos.mk s.2.1 e.col h.2) else 0 := by
  have hL : ∀ c ∈ rowChanges s, ∀ d ∈ rowChanges s, c.source ≠ d.target := by
    intro c hc d hd h
    have he := congrArg LowerPos.row h
    rw [(rowChanges_rows hc).1, (rowChanges_rows hd).2] at he
    exact hs.ne he
  rw [applyChanges_eq_sum _ _ _ _ _ hL, rowChanges, sum_map_filterMap]
  congr 1
  rw [sum_map_at _ _ e.col (List.nodup_finRange n) (by simp)]
  · by_cases he : e.row = s.1
    · by_cases hc : e.col ≤ s.2.1
      · have h : e = LowerPos.mk s.1 e.col (hc.trans hs.le) := LowerPos.ext he rfl
        rw [dite_eq_left ⟨hs, hc⟩, dite_eq_left ⟨he, hc⟩]
        change (if e = LowerPos.mk s.1 e.col _ then x s.2.2 * v _ else 0) = _
        rw [ite_eq_left h]
      · simp [he, hc]
    · by_cases hc : e.col ≤ s.2.1
      · have hne : e ≠ LowerPos.mk s.1 e.col (hc.trans hs.le) :=
          fun h => he (congrArg LowerPos.row h)
        simp [hs, he, hc, hne]
      · simp [he, hc]
  · intro j _ hj
    by_cases hc : j ≤ s.2.1
    · have hne : e ≠ LowerPos.mk s.1 j (hc.trans hs.le) :=
        fun h => hj (congrArg LowerPos.col h).symm
      simp [hs, hc, hne]
    · simp [hc]

/-- All changes of an inverse column shear subtract the same left multiple
of the supplying column. -/
theorem apply_columnChanges (s : Fin n × Fin n × ℕ) (hs : s.2.1 < s.1)
    (x y : ℕ → R) (v : LowerPos n → R) (e : LowerPos n) :
    applyChanges (columnChanges s) x y v e =
      v e + if h : e.col = s.2.1 ∧ s.1 ≤ e.row then
        (-y s.2.2) * v (LowerPos.mk e.row s.1 h.2) else 0 := by
  have hL : ∀ c ∈ columnChanges s, ∀ d ∈ columnChanges s, c.source ≠ d.target := by
    intro c hc d hd h
    have he := congrArg LowerPos.col h
    rw [(columnChanges_cols hc).1, (columnChanges_cols hd).2] at he
    exact hs.ne he.symm
  rw [applyChanges_eq_sum _ _ _ _ _ hL, columnChanges, sum_map_filterMap]
  congr 1
  rw [sum_map_at _ _ e.row (List.nodup_finRange n) (by simp)]
  · by_cases he : e.col = s.2.1
    · by_cases hc : s.1 ≤ e.row
      · have h : e = LowerPos.mk e.row s.2.1 (hs.le.trans hc) := LowerPos.ext rfl he
        rw [dite_eq_left ⟨hs, hc⟩, dite_eq_left ⟨he, hc⟩]
        change (if e = LowerPos.mk e.row s.2.1 _ then (-y s.2.2) * v _ else 0) = _
        rw [ite_eq_left h]
      · simp [he, hc]
    · by_cases hc : s.1 ≤ e.row
      · have hne : e ≠ LowerPos.mk e.row s.2.1 (hs.le.trans hc) :=
          fun h => he (congrArg LowerPos.col h)
        simp [hs, he, hc, hne]
      · simp [he, hc]
  · intro i _ hi
    by_cases hc : s.1 ≤ i
    · have hne : e ≠ LowerPos.mk i s.2.1 (hs.le.trans hc) :=
        fun h => hi (congrArg LowerPos.row h).symm
      simp [hs, hc, hne]
    · simp [hc]

end Counting.Incidence
