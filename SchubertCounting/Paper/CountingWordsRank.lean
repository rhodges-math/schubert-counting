module

public import SchubertCounting.Paper.CountingWordsCoxeter
public import SchubertCounting.BruhatIntervals.Permutations.RankCriterion

/-!
# The rank criterion at a single threshold

The Bruhat order of `S_n` is the rank criterion: `u ≤ w` exactly when every prefix of `u` has at
most as many letters at least `q` as the same prefix of `w` (`permutation_bruhat_iff_ranks`, in
the complementary form of letters below `q`).

Interchanging the values `i, i + 1` in `u`, that is passing to `s_i u`, changes these counts only
at the threshold `i + 1` and for the prefixes containing exactly one of the two letters
(`prefixRank_simple_mul`). Hence if `u ≤ w` and `s_i u > u` but `s_i u ≰ w`, some prefix of `u`
contains `i` and misses `i + 1`, with exactly as many letters greater than `i` as the
corresponding prefix of `w` (`exists_prefix_countAbove_eq`). This is the rank-criterion step for
the suffix at a selected exchange.
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- The number of letters greater than `t` among the first `p` letters of `w`. -/
def countAbove (w : Equiv.Perm (Fin n)) (p : ℕ) (t : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => k.val < p ∧ t < w k).card

/-- The letters greater than `i` and those below `i + 1` together fill a prefix. -/
theorem countAbove_add_prefixRank (w : Equiv.Perm (Fin n)) (p : Fin (n + 1))
    (i : Fin (n - 1)) :
    countAbove w p.val (letterLeft i) +
        prefixRank w p ⟨i.val + 1, by omega⟩ = p.val := by
  unfold countAbove prefixRank
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin n => k.val < p.val)
    (fun k : Fin n => letterLeft i < w k)
  rw [Finset.filter_filter, Finset.filter_filter, Fin.card_filter_val_lt,
    min_eq_right (Nat.lt_succ_iff.mp p.isLt)] at h
  have e : (Finset.univ.filter fun k : Fin n => k.val < p.val ∧ ¬ letterLeft i < w k) =
      Finset.univ.filter fun k : Fin n =>
        k.val < p.val ∧ (w k).val < (⟨i.val + 1, by omega⟩ : Fin (n + 1)).val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, letterLeft, Fin.lt_def, not_lt]
    omega
  rw [e] at h
  exact h

/-- A single indicator as a sum over positions. -/
theorem ite_eq_sum_ite (P : Prop) [Decidable P] (a : Fin n) (p : ℕ) :
    (if P ∧ a.val < p then 1 else 0) =
      ∑ k : Fin n, if P ∧ k.val < p ∧ k = a then 1 else 0 := by
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- Interchanging the values `i, i + 1` changes the prefix counts only at the threshold `i + 1`,
for the prefixes containing exactly one of the two letters. -/
theorem prefixRank_simple_mul (u : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (p q : Fin (n + 1)) :
    prefixRank (adjSwap i * u) p q +
        (if q.val = i.val + 1 ∧ (u.symm (letterLeft i)).val < p.val then 1 else 0) =
      prefixRank u p q +
        (if q.val = i.val + 1 ∧ (u.symm (letterRight i)).val < p.val then 1 else 0) := by
  unfold prefixRank
  rw [ite_eq_sum_ite, ite_eq_sum_ite, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.eq_symm_apply]
  have hs : ((adjSwap i) (u k)).val = if (u k).val = i.val then i.val + 1
      else if (u k).val = i.val + 1 then i.val else (u k).val := by
    simp only [adjSwap, Equiv.swap_apply_def, letterLeft, letterRight, Fin.ext_iff]
    split_ifs <;> simp_all
  simp only [Fin.ext_iff, letterLeft, letterRight, hs]
  split_ifs <;> omega

/-- `s_i u > u` means that `i` comes before `i + 1` in `u`. -/
theorem symm_letterLeft_lt_of_length (u : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (hasc : (permutationCoxeterSystem n).length ((permutationCoxeterSystem n).simple i * u) =
      (permutationCoxeterSystem n).length u + 1) :
    u.symm (letterLeft i) < u.symm (letterRight i) := by
  set cs := permutationCoxeterSystem n
  have hinv : ¬ cs.IsRightDescent u⁻¹ i := by
    rw [cs.not_isRightDescent_iff, ← cs.length_inv (u⁻¹ * cs.simple i), mul_inv_rev, inv_inv,
      cs.inv_simple, cs.length_inv, hasc]
  rw [isRightDescent_iff_letters, not_lt, Equiv.Perm.inv_def] at hinv
  refine lt_of_le_of_ne hinv fun h => ?_
  have := congrArg Fin.val (u.symm.injective h)
  simp [letterLeft, letterRight] at this

/-- **The rank criterion at threshold `i`.** If `u ≤ w`, `s_i u > u` and `s_i u ≰ w`, then some
prefix of `u` contains `i` and misses `i + 1`, with exactly as many letters greater than `i` as
the corresponding prefix of `w`. -/
theorem exists_prefix_countAbove_eq (u w : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (huw : (permutationCoxeterSystem n).BruhatLE u w)
    (hasc : (permutationCoxeterSystem n).length ((permutationCoxeterSystem n).simple i * u) =
      (permutationCoxeterSystem n).length u + 1)
    (hnot : ¬ (permutationCoxeterSystem n).BruhatLE ((permutationCoxeterSystem n).simple i * u) w) :
    ∃ p : ℕ, (u.symm (letterLeft i)).val < p ∧ p ≤ (u.symm (letterRight i)).val ∧
      countAbove u p (letterLeft i) = countAbove w p (letterLeft i) := by
  have hlt := symm_letterLeft_lt_of_length u i hasc
  rw [permutation_bruhat_iff_ranks] at huw hnot
  push Not at hnot
  obtain ⟨p, q, hpq⟩ := hnot
  have hkey := prefixRank_simple_mul u i p q
  rw [← simple_eq_adjSwap] at hkey
  have hw := huw p q
  have hcases : q.val = i.val + 1 ∧ (u.symm (letterLeft i)).val < p.val ∧
      ¬ (u.symm (letterRight i)).val < p.val := by
    by_contra hc
    split_ifs at hkey with h1 h2 h2
    · omega
    · exact hc ⟨h1.1, h1.2, fun h => h2 ⟨h1.1, h⟩⟩
    · omega
    · omega
  obtain ⟨hq, hp1, hp2⟩ := hcases
  refine ⟨p.val, hp1, by omega, ?_⟩
  have hqi : q = ⟨i.val + 1, by omega⟩ := Fin.ext hq
  rw [hqi] at hkey hpq hw
  have hu := countAbove_add_prefixRank u p i
  have hw' := countAbove_add_prefixRank w p i
  simp only [hp1, hp2, and_self, and_false, ↓reduceIte] at hkey
  omega

end Counting
