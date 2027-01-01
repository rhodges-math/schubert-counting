module

public import SchubertCounting.BruhatIntervals.Permutations.RankRecursion

/-! # Adjacent descent recurrences for permutation rank inequalities -/

@[expose] public section

namespace BruhatIntervals.TypeA

private theorem descending_middle (x₁ x₂ y₁ y₂ q A B : ℕ)
    (hx : x₂ < x₁) (hy : y₂ < y₁) (hbefore : A ≤ B)
    (hafter : A + (if x₁ < q then 1 else 0) + (if x₂ < q then 1 else 0) ≤
      B + (if y₁ < q then 1 else 0) + (if y₂ < q then 1 else 0)) :
    (A + (if x₁ < q then 1 else 0) ≤ B + (if y₁ < q then 1 else 0)) ∧
      (A + (if x₂ < q then 1 else 0) ≤ B + (if y₂ < q then 1 else 0)) := by
  by_cases hx₁ : x₁ < q <;> by_cases hx₂ : x₂ < q <;>
    by_cases hy₁ : y₁ < q <;> by_cases hy₂ : y₂ < q <;>
    simp only [hx₁, hx₂, hy₁, hy₂, ite_true, ite_false] at hafter ⊢ <;> omega

private theorem ascending_middle (x₁ x₂ y₁ y₂ q A B : ℕ)
    (hy : y₁ < y₂) (hbefore : A ≤ B)
    (hafter : A + (if x₁ < q then 1 else 0) + (if x₂ < q then 1 else 0) ≤
      B + (if y₁ < q then 1 else 0) + (if y₂ < q then 1 else 0)) :
    A + (if x₂ < q then 1 else 0) ≤ B + (if y₁ < q then 1 else 0) := by
  by_cases hx₁ : x₁ < q <;> by_cases hx₂ : x₂ < q <;>
    by_cases hy₁ : y₁ < q <;> by_cases hy₂ : y₂ < q <;>
    simp only [hx₁, hx₂, hy₁, hy₂, ite_true, ite_false] at hafter ⊢ <;> omega

/-- Swapping a common adjacent descent preserves all rank inequalities. -/
theorem prefixRanks_common_descent {n : ℕ} (u w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.val = a.val + 1) (hu : u b < u a) (hw : w b < w a) :
    (∀ p q : Fin (n + 1), prefixRank w p q ≤ prefixRank u p q) ↔
      ∀ p q : Fin (n + 1), prefixRank (w * Equiv.swap a b) p q ≤
        prefixRank (u * Equiv.swap a b) p q := by
  constructor
  · intro h p q
    by_cases hmid : p.val = b.val
    · have hp : p = a.succ := Fin.ext (hmid.trans hab)
      subst p
      have hbefore := h a.castSucc q
      have hafter := h b.succ q
      rw [prefixRank_adjacent_two w a b hab q, prefixRank_adjacent_two u a b hab q] at hafter
      have hm := descending_middle (w a).val (w b).val (u a).val (u b).val q.val
        (prefixRank w a.castSucc q) (prefixRank u a.castSucc q) hw hu hbefore hafter
      rw [prefixRank_swap_middle w a b hab q, prefixRank_swap_middle u a b hab q]
      exact hm.2
    · rw [prefixRank_swap_fixed w a b p q (by omega),
        prefixRank_swap_fixed u a b p q (by omega)]
      exact h p q
  · intro h p q
    by_cases hmid : p.val = b.val
    · have hp : p = a.succ := Fin.ext (hmid.trans hab)
      subst p
      have hbefore := h a.castSucc q
      have hafter := h b.succ q
      rw [prefixRank_swap_fixed w a b a.castSucc q (by simp only [Fin.val_castSucc]; omega),
        prefixRank_swap_fixed u a b a.castSucc q (by
          simp only [Fin.val_castSucc]; omega)] at hbefore
      rw [prefixRank_swap_fixed w a b b.succ q (by simp only [Fin.val_succ]; omega),
        prefixRank_swap_fixed u a b b.succ q (by simp only [Fin.val_succ]; omega),
        prefixRank_adjacent_two w a b hab q, prefixRank_adjacent_two u a b hab q] at hafter
      have hm := descending_middle (w a).val (w b).val (u a).val (u b).val q.val
        (prefixRank w a.castSucc q) (prefixRank u a.castSucc q) hw hu hbefore hafter
      rw [prefixRank_step, prefixRank_step]
      exact hm.1
    · have hp : a.val < p.val ↔ b.val < p.val := by omega
      simpa only [prefixRank_swap_fixed w a b p q hp, prefixRank_swap_fixed u a b p q hp]
        using h p q

/-- An upper adjacent descent can be removed when the lower permutation has an ascent. -/
theorem prefixRanks_upper_descent {n : ℕ} (u w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.val = a.val + 1) (hu : u a < u b) (hw : w b < w a) :
    (∀ p q : Fin (n + 1), prefixRank w p q ≤ prefixRank u p q) ↔
      ∀ p q : Fin (n + 1), prefixRank (w * Equiv.swap a b) p q ≤ prefixRank u p q := by
  constructor
  · intro h p q
    by_cases hmid : p.val = b.val
    · have hp : p = a.succ := Fin.ext (hmid.trans hab)
      subst p
      have hbefore := h a.castSucc q
      have hafter := h b.succ q
      rw [prefixRank_adjacent_two w a b hab q, prefixRank_adjacent_two u a b hab q] at hafter
      have hm := ascending_middle (w a).val (w b).val (u a).val (u b).val q.val
        (prefixRank w a.castSucc q) (prefixRank u a.castSucc q) hu hbefore hafter
      rw [prefixRank_swap_middle w a b hab q, prefixRank_step]
      exact hm
    · rw [prefixRank_swap_fixed w a b p q (by omega)]
      exact h p q
  · intro h p q
    exact (prefixRank_swap_inversion w a b (by change a.val < b.val; omega) hw p q).trans (h p q)

end BruhatIntervals.TypeA
