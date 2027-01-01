module

public import SchubertCounting.Paper.CountingRankMonk
public import SchubertCounting.FlagVarieties.TypeA.Permutations.AdjacentSwapLength

/-!
# Inversions internal to a consecutive interval

The usual adjacent-pair involution is compatible with restricting both positions
to a consecutive interval. Thus an internal descent removes one internal inversion.
-/

@[expose] public section

namespace Counting.RankExample

open Schubert.FinPermutation

variable {n : ℕ}

/-- The inversions whose two positions are both in the half-open interval [a, b). -/
def intervalInversions (p : Schubert.FinPermutation n) (a b : ℕ) : Finset (Fin n × Fin n) :=
  p.inversionSet.filter fun (i, j) => a ≤ i.val ∧ j.val < b

/-- The number of inversions internal to the interval. -/
def intervalLength (p : Schubert.FinPermutation n) (a b : ℕ) : ℕ := (intervalInversions p a b).card

private theorem swapped_ge (d : AdjacentPosition n) {a : ℕ}
    (ha : a ≤ d.left.val) (i : Fin n) :
    a ≤ (adjacentTransposition d i).val ↔ a ≤ i.val := by
  have hright : a ≤ d.left.val + 1 := by omega
  by_cases hl : i = d.left
  · subst i
    simp [adjacentTransposition, ha, hright]
  by_cases hr : i = d.right
  · subst i
    simp [adjacentTransposition, ha, hright]
  rw [adjacentTransposition, Equiv.swap_apply_of_ne_of_ne hl hr]

private theorem swapped_lt (d : AdjacentPosition n) {b : ℕ}
    (hb : d.right.val < b) (i : Fin n) :
    (adjacentTransposition d i).val < b ↔ i.val < b := by
  rw [AdjacentPosition.right_val] at hb
  have hleft : d.left.val < b := by omega
  by_cases hl : i = d.left
  · subst i
    simp [adjacentTransposition, hleft, hb]
  by_cases hr : i = d.right
  · subst i
    simp [adjacentTransposition, hleft, hb]
  rw [adjacentTransposition, Equiv.swap_apply_of_ne_of_ne hl hr]

private theorem interval_mem_iff (p : Schubert.FinPermutation n) {a b : ℕ} {e : Fin n × Fin n} :
    e ∈ intervalInversions p a b ↔ e ∈ p.inversionSet ∧ a ≤ e.1.val ∧ e.2.val < b :=
  Finset.mem_filter

/-- Swapping an adjacent descent internal to the interval decreases its length by one. -/
theorem intervalLength_swap (p : Schubert.FinPermutation n) (d : AdjacentPosition n) {a b : ℕ}
    (ha : a ≤ d.left.val) (hb : d.right.val < b) (hd : p.HasDescent d.left) :
    intervalLength (p.rightAdjacentSwap d) a b + 1 = intervalLength p a b := by
  classical
  have hm : (d.left, d.right) ∈ intervalInversions p a b :=
    (interval_mem_iff p).mpr ⟨(mem_inversionSet_iff _ _ _).mpr
      ⟨d.left_lt_right, (hasDescent_left_iff p d).mp hd⟩, ha, hb⟩
  have hc : (intervalInversions (p.rightAdjacentSwap d) a b).card =
      ((intervalInversions p a b).erase (d.left, d.right)).card := by
    apply Finset.card_bij (fun e _ => adjacentPairSwap d e)
    · intro e he
      obtain ⟨he, hleft, hright⟩ := (interval_mem_iff (p.rightAdjacentSwap d)).mp he
      obtain ⟨hne, hinv⟩ := Finset.mem_erase.mp
        (adjacentPairSwap_mem_erase_inversionSet p d hd he)
      exact Finset.mem_erase.mpr ⟨hne, (interval_mem_iff p).mpr ⟨hinv,
        (swapped_ge d ha e.1).2 hleft, (swapped_lt d hb e.2).2 hright⟩⟩
    · intro e _ f _ hef
      exact (adjacentPairSwap d).injective hef
    · intro e he
      obtain ⟨hne, hex⟩ := Finset.mem_erase.mp he
      obtain ⟨hinv, hleft, hright⟩ := (interval_mem_iff p).mp hex
      exact ⟨adjacentPairSwap d e, (interval_mem_iff (p.rightAdjacentSwap d)).mpr ⟨
        adjacentPairSwap_mem_swapped_inversions p d (Finset.mem_erase.mpr ⟨hne, hinv⟩),
        (swapped_ge d ha e.1).2 hleft, (swapped_lt d hb e.2).2 hright⟩,
        adjacentPairSwap_involutive d e⟩
  rw [intervalLength, intervalLength, hc, Finset.card_erase_add_one hm]

/-- A nonempty internal inversion set has an adjacent descent within the interval. -/
theorem exists_internal_descent (p : Schubert.FinPermutation n) (a b : ℕ)
    (h : 0 < intervalLength p a b) :
    ∃ d : AdjacentPosition n, a ≤ d.left.val ∧ d.right.val < b ∧ p.HasDescent d.left := by
  classical
  by_contra hn
  have hinc (d : AdjacentPosition n) (ha : a ≤ d.left.val) (hb : d.right.val < b) :
      p d.left ≤ p d.right := by
    by_contra! hdesc
    exact hn ⟨d, ha, hb, (hasDescent_left_iff p d).2 hdesc⟩
  have hmono : ∀ t (x y : Fin n), y.val = x.val + t → a ≤ x.val → y.val < b → p x ≤ p y := by
    intro t
    induction t with
    | zero =>
      intro x y he _ _
      exact (congrArg p (Fin.ext (by omega) : x = y)).le
    | succ t ih =>
      intro x y he hx hy
      let d := AdjacentPosition.endingAt y (by omega)
      have hd : d.left.val = y.val - 1 := rfl
      have hl : a ≤ d.left.val := by omega
      have hr : d.right = y := Fin.ext (by rw [AdjacentPosition.right_val, hd]; omega)
      have hh := hinc d hl (by rwa [hr])
      rw [hr] at hh
      exact (ih x d.left (by omega) hx (by omega)).trans hh
  obtain ⟨⟨i, j⟩, hmem⟩ := Finset.card_pos.mp h
  have ⟨he, hi, hj⟩ := (interval_mem_iff p).mp hmem
  have ⟨hij, hp⟩ := (mem_inversionSet_iff p i j).mp he
  exact (not_lt_of_ge (hmono (j.val - i.val) i j (by omega) hi hj)) hp

end Counting.RankExample
