import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega
import Mathlib.GroupTheory.Perm.Basic

/-!
# Recognizing coordinate reflection functionals

The two probes `eᵢ-eₖ` and `eⱼ-eₖ` force the intermediate functional value. When there are
only two coordinate labels, the prescribed value on `eᵢ-eⱼ` already determines every difference.
-/

namespace Function

/-- An integral reflection preserving the bounds of coordinate roots swaps its two labels. -/
theorem coordinate_reflection_coeff {α : Type*} [DecidableEq α] (c : α → ℤ) (i j : α)
    (hij : i ≠ j) (hself : c i - c j = 2)
    (hbound : ∀ a b, a ≠ b → ∀ k,
      let value : ℤ := (if k = a then 1 else 0) - (if k = b then 1 else 0) -
        (c a - c b) * ((if k = i then 1 else 0) - (if k = j then 1 else 0));
      -1 ≤ value ∧ value ≤ 1) :
    ∀ a b, c a - c b =
      ((if a = i then 1 else 0) - (if a = j then 1 else 0)) -
        ((if b = i then 1 else 0) - (if b = j then 1 else 0)) := by
  have hinter : ∀ k, k ≠ i → k ≠ j → c i - c k = 1 := by
    intro k hki hkj
    have hu := hbound i k (Ne.symm hki) j
    have hv := hbound j k (Ne.symm hkj) i
    simp only [ite_eq_right (Ne.symm hij), ite_eq_right (Ne.symm hkj), ite_true,
      ite_eq_right hij, ite_eq_right (Ne.symm hki), sub_zero, zero_sub,
      mul_neg_one, sub_neg_eq_add, zero_add, mul_one] at hu hv
    omega
  have hci : ∀ a, c i - c a = if a = i then 0 else if a = j then 2 else 1 := by
    intro a
    by_cases hai : a = i
    · subst a
      simp
    by_cases haj : a = j
    · subst a
      simpa only [ite_eq_right (Ne.symm hij), ite_true] using hself
    · simpa only [ite_eq_right hai, ite_eq_right haj] using hinter a hai haj
  intro a b
  have ha := hci a
  have hb := hci b
  split_ifs at ha hb ⊢ <;> subst_vars <;> first | contradiction | omega

/-- Coordinate transposition has the corresponding integral reflection formula on differences. -/
theorem coordinate_swap_difference {α : Type*} [DecidableEq α] (i j : α) (hij : i ≠ j)
    (a b k : α) :
    ((if k = Equiv.swap i j a then 1 else 0) -
      (if k = Equiv.swap i j b then 1 else 0) : ℤ) =
      ((if k = a then 1 else 0) - (if k = b then 1 else 0)) -
        (((if a = i then 1 else 0) - (if a = j then 1 else 0)) -
          ((if b = i then 1 else 0) - (if b = j then 1 else 0))) *
          ((if k = i then 1 else 0) - (if k = j then 1 else 0)) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | contradiction | omega

end Function
