module

public import SchubertCounting.BruhatIntervals.Permutations.RankCounts

/-! # The identity case of the permutation rank criterion -/

@[expose] public section

namespace BruhatIntervals.TypeA

/-- A finite permutation which never increases a position is the identity. -/
theorem perm_eq_one_of_apply_le {n : ℕ} (w : Equiv.Perm (Fin n)) (hle : ∀ i, w i ≤ i) :
    w = 1 := by
  have hself : ∀ m : ℕ, ∀ i : Fin n, i.val = m → w i = i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro i him
        by_cases heq : w i = i
        · exact heq
        · have hneq : (w i).val ≠ i.val := fun hval => heq (Fin.ext hval)
          have hlt : (w i).val < m := by have hi := hle i; omega
          have hwi := ih (w i).val hlt (w i) rfl
          exact w.injective hwi
  apply Equiv.ext
  intro i
  exact hself i.val i rfl

/-- A permutation whose ranks dominate the identity's ranks is itself the identity. -/
theorem eq_one_of_identity_ranks {n : ℕ} (w : Equiv.Perm (Fin n))
    (hranks : ∀ p q : Fin (n + 1), prefixRank (1 : Equiv.Perm (Fin n)) p q ≤ prefixRank w p q) :
    w = 1 := by
  apply perm_eq_one_of_apply_le w
  intro i
  let S := Finset.univ.filter (fun j : Fin n => j.val < i.val + 1 ∧ (w j).val < i.val + 1)
  let T := Finset.univ.filter (fun j : Fin n => j.val < i.val + 1)
  have hsubset : S ⊆ T := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  have hcard : T.card = i.val + 1 := by
    change (Finset.univ.filter (fun j : Fin n => j.val < i.val + 1)).card = i.val + 1
    rw [Fin.card_filter_val_lt]
    have hi := i.isLt
    omega
  have hrank := hranks i.succ i.succ
  rw [prefixRank_one, Nat.min_self] at hrank
  change i.val + 1 ≤ S.card at hrank
  have heq : S = T := Finset.eq_of_subset_of_card_le hsubset (by rw [hcard]; exact hrank)
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
  have hiS : i ∈ S := heq.symm ▸ hiT
  exact Nat.le_of_lt_succ (Finset.mem_filter.mp hiS).2.2

end BruhatIntervals.TypeA
