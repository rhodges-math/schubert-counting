module

public import SchubertCounting.BruhatIntervals.Permutations.RankCounts

/-! # One-position recurrences for permutation prefix ranks -/

@[expose] public section

namespace BruhatIntervals.TypeA

/-- Adding the next position adds its value indicator to the rank. -/
theorem prefixRank_step {n : ℕ} (w : Equiv.Perm (Fin n)) (p : Fin n) (q : Fin (n + 1)) :
    prefixRank w p.succ q = prefixRank w p.castSucc q +
      if (w p).val < q.val then 1 else 0 := by
  change (Finset.univ.filter (fun i : Fin n => i.val < p.val + 1 ∧ (w i).val < q.val)).card =
    (Finset.univ.filter (fun i : Fin n => i.val < p.val ∧ (w i).val < q.val)).card + _
  have hnot : p ∉ Finset.univ.filter (fun i : Fin n => i.val < p.val ∧ (w i).val < q.val) := by
    intro hp
    exact (Nat.lt_irrefl p.val) (Finset.mem_filter.mp hp).2.1
  by_cases hv : (w p).val < q.val
  · have hset : Finset.univ.filter (fun i : Fin n => i.val < p.val + 1 ∧ (w i).val < q.val) =
        insert p (Finset.univ.filter (fun i : Fin n => i.val < p.val ∧ (w i).val < q.val)) := by
      ext i
      constructor
      · intro hi
        have hi' := (Finset.mem_filter.mp hi).2
        by_cases hip : i = p
        · exact Finset.mem_insert.mpr (Or.inl hip)
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_filter.mpr
          have hiv : i.val ≠ p.val := fun heq => hip (Fin.ext heq)
          exact ⟨Finset.mem_univ _, by omega, hi'.2⟩
      · intro hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _, hv⟩
        · have hi' := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hi'.2⟩
    rw [hset, Finset.card_insert_of_notMem hnot]
    simp only [hv, ite_true]
  · have hset : Finset.univ.filter (fun i : Fin n => i.val < p.val + 1 ∧ (w i).val < q.val) =
        Finset.univ.filter (fun i : Fin n => i.val < p.val ∧ (w i).val < q.val) := by
      ext i
      constructor
      · intro hi
        have hi' := (Finset.mem_filter.mp hi).2
        have hip : i ≠ p := by intro heq; subst i; exact hv hi'.2
        have hiv : i.val ≠ p.val := fun heq => hip (Fin.ext heq)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hi'.2⟩
      · intro hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hi'.2⟩
    rw [hset]
    simp only [hv, ite_false, add_zero]

/-- Two adjacent positions contribute their two indicators to the preceding prefix. -/
theorem prefixRank_adjacent_two {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.val = a.val + 1) (q : Fin (n + 1)) :
    prefixRank w b.succ q = prefixRank w a.castSucc q +
      (if (w a).val < q.val then 1 else 0) + (if (w b).val < q.val then 1 else 0) := by
  have hcut : b.castSucc = a.succ := Fin.ext hab
  rw [prefixRank_step, hcut, prefixRank_step]

/-- At the cut between adjacent swapped positions, the other value supplies the indicator. -/
theorem prefixRank_swap_middle {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.val = a.val + 1) (q : Fin (n + 1)) :
    prefixRank (w * Equiv.swap a b) a.succ q = prefixRank w a.castSucc q +
      if (w b).val < q.val then 1 else 0 := by
  rw [prefixRank_step, prefixRank_swap_fixed w a b a.castSucc q (by
    simp only [Fin.val_castSucc]; omega)]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

end BruhatIntervals.TypeA
