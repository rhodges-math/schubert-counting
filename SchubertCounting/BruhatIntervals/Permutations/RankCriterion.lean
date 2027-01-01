module

public import SchubertCounting.BruhatIntervals.Permutations.RankIdentity
public import SchubertCounting.BruhatIntervals.Permutations.RankLifting
public import SchubertCounting.BruhatIntervals.Permutations.Size
public import SchubertCounting.BruhatIntervals.Permutations.Bruhat
public import SchubertCounting.BruhatIntervals.Order.Basic

/-! # The rank criterion for the canonical permutation Bruhat order -/

@[expose] public section

namespace BruhatIntervals.TypeA

private theorem bruhat_ranks_succ (n : ℕ) (u w : Equiv.Perm (Fin (n + 1))) :
    (coxeterSystem n).BruhatLE u w ↔
      ∀ p q : Fin (n + 2), prefixRank w p q ≤ prefixRank u p q := by
  let cs := coxeterSystem n
  suffices ∀ m (w : Equiv.Perm (Fin (n + 1))), cs.length w = m →
      ∀ u, cs.BruhatLE u w ↔ ∀ p q : Fin (n + 2), prefixRank w p q ≤ prefixRank u p q from
    this _ w rfl u
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro w hwlen u
      by_cases hw : w = 1
      · subst w
        rw [cs.bruhatLE_one_iff]
        constructor
        · intro hu
          subst u
          exact fun _ _ => le_rfl
        · exact eq_one_of_identity_ranks u
      · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
        have hlength := cs.isRightDescent_iff.mp hi
        have hless : cs.length (w * cs.simple i) < m := by omega
        have hwvalues : w i.succ < w i.castSucc := (isRightDescent_iff n w i).mp hi
        have hsimple : cs.simple i = Equiv.swap i.castSucc i.succ := coxeterSystem_simple n i
        by_cases hu : cs.IsRightDescent u i
        · have horder := BruhatIntervals.bruhatLE_descent_iff cs i hu hi
          have hrecursive := ih _ hless (w * cs.simple i) rfl (u * cs.simple i)
          rw [horder, hrecursive]
          have huvalues := (isRightDescent_iff n u i).mp hu
          rw [hsimple]
          exact (prefixRanks_common_descent u w i.castSucc i.succ rfl huvalues hwvalues).symm
        · have horder : cs.BruhatLE u w ↔ cs.BruhatLE u (w * cs.simple i) := by
            constructor
            · intro huw
              exact BruhatIntervals.bruhatLE_mul_of_ascent cs huw i hu
            · intro huw
              simpa only [cs.simple_mul_simple_cancel_right] using
                BruhatIntervals.bruhatLE_mul_of_ascent cs huw i hu
          have hrecursive := ih _ hless (w * cs.simple i) rfl u
          rw [horder, hrecursive]
          have huvalues := (not_isRightDescent_iff n u i).mp hu
          rw [hsimple]
          exact (prefixRanks_upper_descent u w i.castSucc i.succ rfl huvalues hwvalues).symm

/-- Canonical Bruhat comparison is equivalent to all finite prefix rank inequalities. -/
theorem permutation_bruhat_iff_ranks (n : ℕ) (u w : Equiv.Perm (Fin n)) :
    (permutationCoxeterSystem n).BruhatLE u w ↔
      ∀ p q : Fin (n + 1), prefixRank w p q ≤ prefixRank u p q := by
  cases n with
  | zero =>
      constructor
      · intro _
        have huw : u = w := Subsingleton.elim _ _
        subst u
        exact fun _ _ => le_rfl
      · intro _
        exact permutationCoxeterSystem_bruhatLE_zero u w
  | succ n => exact bruhat_ranks_succ n u w

end BruhatIntervals.TypeA
