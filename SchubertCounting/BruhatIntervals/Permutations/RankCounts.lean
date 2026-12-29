import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Fin.Basic

/-! # Finite prefix rank counts for permutations -/

namespace BruhatIntervals.TypeA

/-- Count positions before a cutoff whose values lie before a second cutoff. -/
def prefixRank {n : ℕ} (w : Equiv.Perm (Fin n)) (p q : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < p.val ∧ (w i).val < q.val)).card

/-- A swap does not change a prefix count when both positions lie on the same side of its cut. -/
theorem prefixRank_swap_fixed {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (p q : Fin (n + 1)) (hab : a.val < p.val ↔ b.val < p.val) :
    prefixRank (w * Equiv.swap a b) p q = prefixRank w p q := by
  have hcut : ∀ i : Fin n, (Equiv.swap a b i).val < p.val ↔ i.val < p.val := by
    intro i
    by_cases ha : i = a
    · subst i
      simpa only [Equiv.swap_apply_left] using hab.symm
    by_cases hb : i = b
    · subst i
      simpa only [Equiv.swap_apply_right] using hab
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  unfold prefixRank
  apply Finset.card_bij (fun i _ => Equiv.swap a b i)
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcut i).mpr hi'.1, hi'.2⟩
  · intro i hi j hj hij
    exact (Equiv.swap a b).injective hij
  · intro i hi
    refine ⟨Equiv.swap a b i, ?_, Equiv.swap_apply_self a b i⟩
    have hi' := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcut i).mpr hi'.1, ?_⟩
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_self] using hi'.2

/-- Exchanging an inverted pair increases every prefix rank count. -/
theorem prefixRank_swap_inversion {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : a < b) (hw : w b < w a) (p q : Fin (n + 1)) :
    prefixRank w p q ≤ prefixRank (w * Equiv.swap a b) p q := by
  by_cases hpa : p.val ≤ a.val
  · rw [prefixRank_swap_fixed w a b p q (by omega)]
  by_cases hbp : b.val < p.val
  · rw [prefixRank_swap_fixed w a b p q (by omega)]
  unfold prefixRank
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  refine ⟨hi.1, ?_⟩
  by_cases ha : i = a
  · subst i
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      (lt_trans (show (w b).val < (w a).val from hw) hi.2)
  have hb : i ≠ b := by intro heq; subst i; omega
  simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb] using hi.2

/-- Identity prefixes contain exactly the smaller of their two cutoff sizes. -/
theorem prefixRank_one {n : ℕ} (p q : Fin (n + 1)) :
    prefixRank (1 : Equiv.Perm (Fin n)) p q = min p.val q.val := by
  have hset : (Finset.univ.filter (fun i : Fin n => i.val < p.val ∧
      ((1 : Equiv.Perm (Fin n)) i).val < q.val)) =
      Finset.univ.filter (fun i : Fin n => i.val < min p.val q.val) := by
    ext i
    constructor
    · intro hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_min hi'.1 hi'.2⟩
    · intro hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_min_iff.mp hi').1,
        (lt_min_iff.mp hi').2⟩
  unfold prefixRank
  rw [hset, Fin.card_filter_val_lt]
  have hp := p.isLt
  have hq := q.isLt
  omega

end BruhatIntervals.TypeA
