import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! # Finding the stretch generator by counting roots -/

namespace Counting

open Polynomial

variable {K : Type*} [Field K] [Finite K]

private theorem foldedScalarOrder_pos {x : K} (hx : x ≠ 0) : 0 < orderOf x := by
  let u := Units.mk0 x hx
  change 0 < orderOf (u : K)
  rw [orderOf_units]
  exact orderOf_pos u

/-- A nonzero candidate passes the order test exactly when none of the tested powers is one. -/
theorem foldedOrder_test {x : K} (hx : x ≠ 0) (m : ℕ) :
    m < orderOf x ↔ ∀ j : Fin m, x ^ (j.val + 1) ≠ 1 := by
  constructor
  · intro h j he
    have hh := Nat.le_of_dvd (Nat.succ_pos j.val) (orderOf_dvd_of_pow_eq_one he)
    omega
  · intro h
    by_contra! hm
    have hPos := foldedScalarOrder_pos hx
    let j : Fin m := ⟨orderOf x - 1, by omega⟩
    apply h j
    have he : j.val + 1 = orderOf x := by change orderOf x - 1 + 1 = orderOf x; omega
    rw [he, pow_orderOf_eq_one]

/-- Every set of more than m squared distinct nonzero candidates contains a stretch generator. -/
theorem exists_foldedOrder_of_large_trials (m : ℕ) (T : Finset K) (hT : m * m < T.card)
    (h0 : (0 : K) ∉ T) : ∃ x ∈ T, m < orderOf x := by
  classical
  let P (i : ℕ) : K[X] := X ^ (i + 1) - C 1
  let S := (Finset.range m).biUnion fun i => (P i).roots.toFinset
  have hn (i : ℕ) : P i ≠ 0 := by
    have hd : (P i).natDegree = i + 1 := natDegree_X_pow_sub_C
    intro hz
    rw [hz, natDegree_zero] at hd
    omega
  have hCard : S.card ≤ m * m := by
    simpa only [S, Finset.card_range] using
      Finset.card_biUnion_le_card_mul (Finset.range m) (fun i => (P i).roots.toFinset) m
        (fun i hi => ((Multiset.toFinset_card_le _).trans
          (card_roots_X_pow_sub_C (Nat.succ_pos i) (1 : K))).trans
            (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  by_contra! h
  have hSub : T ⊆ S := by
    intro x hx
    have hx0 : x ≠ 0 := fun he => h0 (he ▸ hx)
    have hxPos := foldedScalarOrder_pos hx0
    have hxBound := h x hx
    let j := orderOf x - 1
    have hj : j < m := by dsimp [j]; omega
    have he : j + 1 = orderOf x := by dsimp [j]; omega
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_range.mpr hj, Multiset.mem_toFinset.mpr ((mem_roots (hn j)).mpr ?_)⟩
    simp [IsRoot, P, he, pow_orderOf_eq_one]
  exact (Nat.not_le_of_lt hT) ((Finset.card_le_card hSub).trans hCard)

end Counting
