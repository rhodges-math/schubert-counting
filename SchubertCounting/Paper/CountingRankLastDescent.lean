module

public import SchubertCounting.Paper.CountingRankTransition

/-!
# The last-descent choice in the Monk recurrence

After exchanging the last descent with its rightmost smaller value, the increasing
suffix forces a unique positive term. The compensation terms have a lexicographically
larger second factor of the same inversion length.
-/

@[expose] public section

namespace Counting.RankExample

open Schubert.FinPermutation

variable {n : ℕ}

/-- A last-descent exchange has an increasing suffix with a rightmost smaller value. -/
structure LastDescent (q : Permutation n) (r s : Fin n) : Prop where
  /-- The exchange lies to the right of the last descent. -/
  ordered : r < s
  /-- The exchange position is smaller in value. -/
  descending : q s < q r
  /-- The suffix after the descent is strictly increasing. -/
  increasing : ∀ i j : Fin n, r < i → i < j → q i < q j
  /-- The selected smaller suffix value is the last one. -/
  terminal : ∀ j : Fin n, s < j → q r < q j

private theorem exchange_left (q : Permutation n) (r s : Fin n) :
    exchange q r s r = q s := by
  simp [exchange, Equiv.Perm.mul_apply]

private theorem exchange_right (q : Permutation n) (r s : Fin n) :
    exchange q r s s = q r := by
  simp [exchange, Equiv.Perm.mul_apply]

private theorem exchange_other (q : Permutation n) {r s t : Fin n}
    (hr : t ≠ r) (hs : t ≠ s) : exchange q r s t = q t := by
  rw [exchange, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr hs]

private theorem exchange_involution (q : Permutation n) (r s : Fin n) :
    exchange (exchange q r s) r s = q := by
  rw [exchange, exchange, Equiv.mul_swap_mul_self]

/-- The original permutation is the lowered permutation's unique positive cover at the descent. -/
theorem LastDescent.unique_rise {q : Permutation n} {r s : Fin n} (h : LastDescent q r s) :
    gapFree (exchange q r s) r s ∧ ∀ j, gapFree (exchange q r s) r j → j = s := by
  let b := exchange q r s
  have hleft : b r = q s := exchange_left q r s
  have hright : b s = q r := exchange_right q r s
  have hbefore (j : Fin n) (hr : r < j) (hs : j < s) : b j < b r := by
    rw [show b j = q j from exchange_other q hr.ne' hs.ne, hleft]
    exact h.increasing j s hr hs
  have hafter (j : Fin n) (hs : s < j) : b s < b j := by
    rw [show b j = q j from exchange_other q (h.ordered.trans hs).ne' hs.ne', hright]
    exact h.terminal j hs
  have hbr : b r < b s := by rw [hleft, hright]; exact h.descending
  refine ⟨⟨h.ordered, hbr, ?_⟩, ?_⟩
  · intro j hr hs hj
    exact (hbefore j hr hs).not_ge hj.1.le
  · intro j hj
    rcases lt_trichotomy j s with hjs | he | hsj
    · exact ((hbefore j hj.1 hjs).not_ge hj.2.1.le).elim
    · exact he
    · exact (hj.2.2 s h.ordered hsj ⟨hbr, hafter j hsj⟩).elim

/-- Monk's recurrence at the last descent, with the two signs of its first term displayed. -/
theorem LastDescent.recurrence {q : Permutation n} {r s : Fin n} (h : LastDescent q r s)
    (p w : Permutation n) :
    let b := exchange q r s
    coefficient p q w =
      riseTerms r p (fun y => coefficient y b w) - fallTerms r p (fun y => coefficient y b w) +
        fallTerms r b (fun y => coefficient p y w) := by
  obtain ⟨hcover, hun⟩ := h.unique_rise
  simpa only [exchange_involution] using monk_transition r s p (exchange q r s) w hcover hun

/-- The first argument-changing branch lowers the inversion length of the second factor. -/
theorem LastDescent.lower_length {q : Permutation n} {r s : Fin n} (h : LastDescent q r s) :
    length (exchange q r s) + 1 = length q := by
  have he := (gapFree_iff_length _ h.ordered).1 h.unique_rise.1
  change length (exchange (exchange q r s) r s) = _ at he
  rw [exchange_involution q r s] at he
  exact he.symm

end Counting.RankExample
