module

public import SchubertCounting.FlagVarieties.TypeA.Permutations.BruhatGraded

/-! # Block-increasing representatives for retained flag ranks -/

@[expose] public section

namespace Counting

open Schubert FinPermutation

variable {n s : ℕ}

/-- A permutation represents a partial cell minimally when it has no descent
inside any of the blocks defined by the retained ranks. -/
def PartialSchubertMinimal (d : Fin s → Fin (n + 1)) (w : FinPermutation n) : Prop :=
  ∀ a : AdjacentPosition n, (∀ i, (d i).val ≠ a.right.val) → ¬ w.HasDescent a.left

/-- A right factor is parabolic for these retained ranks if it preserves each
of the initial coordinate sets. -/
def PreservesRetainedRanks (d : Fin s → Fin (n + 1)) (b : FinPermutation n) : Prop :=
  ∀ i k, (b k).val < (d i).val ↔ k.val < (d i).val

/-- Inversions of a minimal partial index must cross a retained rank. -/
theorem partial_inversion_crosses {d : Fin s → Fin (n + 1)} {w : FinPermutation n}
    (hw : PartialSchubertMinimal d w) {j k : Fin n} (hjk : j < k) (hwjk : w k < w j) :
    ∃ i, j.val < (d i).val ∧ (d i).val ≤ k.val := by
  by_contra h
  have hinc : ∀ m : ℕ, ∀ r : Fin n, r.val = m → j ≤ r → r ≤ k → w j ≤ w r := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r hr hjr hrk
      by_cases heq : r = j
      · rw [heq]
      · have hjrval : j.val ≤ r.val := hjr
        have hne : j.val ≠ r.val := fun e => heq (Fin.ext e.symm)
        have hrpos : 0 < r.val := by omega
        have hrlt : r.val < n := r.isLt
        let l : Fin n := ⟨r.val - 1, by omega⟩
        have hl : l.val + 1 < n := by
          change r.val - 1 + 1 < n
          omega
        let a : AdjacentPosition n := ⟨l, hl⟩
        have har : a.right = r := by
          apply Fin.ext
          change r.val - 1 + 1 = r.val
          omega
        have hjl : j ≤ a.left := by
          change j.val ≤ r.val - 1
          omega
        have hlr : a.left < r := har ▸ a.left_lt_right
        have hcut (i : Fin s) : (d i).val ≠ a.right.val := by
          rw [har]
          intro hdi
          exact h ⟨i, by omega, by omega⟩
        have ha := hw a hcut
        rw [hasDescent_left_iff, har, not_lt] at ha
        have hleft : a.left.val < m := by omega
        exact (ih a.left.val hleft a.left rfl hjl (hlr.le.trans hrk)).trans ha
  exact hwjk.not_ge (hinc k.val k rfl hjk.le le_rfl)

private theorem retained_swap {d : Fin s → Fin (n + 1)} (a : AdjacentPosition n)
    (ha : ∀ i, (d i).val ≠ a.right.val) :
    PreservesRetainedRanks d (adjacentTransposition a) := by
  intro i k
  have hcut : a.left.val < (d i).val ↔ a.right.val < (d i).val := by
    have h := ha i
    rw [AdjacentPosition.right_val] at h ⊢
    omega
  by_cases hleft : k = a.left
  · subst k
    rw [adjacentTransposition, Equiv.swap_apply_left]
    exact hcut.symm
  by_cases hright : k = a.right
  · subst k
    rw [adjacentTransposition, Equiv.swap_apply_right]
    exact hcut
  rw [adjacentTransposition, Equiv.swap_apply_of_ne_of_ne hleft hright]

private theorem retained_mul {d : Fin s → Fin (n + 1)} {a b : FinPermutation n}
    (ha : PreservesRetainedRanks d a) (hb : PreservesRetainedRanks d b) :
    PreservesRetainedRanks d (a * b) :=
  fun i k => (ha i (b k)).trans (hb i k)

/-- Swapping an adjacent descent moves weakly down in the southwest rank order. -/
private theorem right_swap_below (w : FinPermutation n) (a : AdjacentPosition n)
    (ha : w.HasDescent a.left) : StrongBruhatLE (w.rightAdjacentSwap a) w := by
  classical
  intro p q
  by_cases hp : p = a.left
  · subst p
    have h₁ := bruhatRank_right_eq_left_add_ite (w.rightAdjacentSwap a) a q
    have h₂ := bruhatRank_right_eq_left_add_ite w a q
    rw [bruhatRank_rightAdjacentSwap_eq_of_ne w a _ _ a.left_ne_right.symm,
      rightAdjacentSwap_apply_right] at h₁
    have hd := (hasDescent_left_iff w a).mp ha
    by_cases hq : q ≤ w a.right
    · have hq' := hq.trans hd.le
      simp only [ite_eq_left hq, ite_eq_left hq'] at h₁ h₂
      omega
    · rw [ite_eq_right hq] at h₂
      split_ifs at h₁ <;> omega
  · rw [bruhatRank_rightAdjacentSwap_eq_of_ne w a p q hp]

/-- Sorting each block by adjacent descents gives a weakly lower Bruhat index
and changes the original permutation only by a right parabolic factor. -/
theorem exists_partial_schubert_minimal (d : Fin s → Fin (n + 1)) (w : FinPermutation n) :
    ∃ (u b : FinPermutation n), PartialSchubertMinimal d u ∧
      PreservesRetainedRanks d b ∧ w = u * b ∧ StrongBruhatLE u w := by
  classical
  suffices ∀ m : ℕ, ∀ w : FinPermutation n, w.length = m →
      ∃ (u b : FinPermutation n), PartialSchubertMinimal d u ∧
        PreservesRetainedRanks d b ∧ w = u * b ∧ StrongBruhatLE u w from this _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hv
    by_cases hmin : PartialSchubertMinimal d v
    · exact ⟨v, 1, hmin, fun _ _ => Iff.rfl, (mul_one v).symm, fun _ _ => le_rfl⟩
    unfold PartialSchubertMinimal at hmin
    push Not at hmin
    obtain ⟨a, ha, hd⟩ := hmin
    let v' := v.rightAdjacentSwap a
    have hlen : v'.length < m := by
      have h := length_rightAdjacentSwap_of_descent v a hd
      change v'.length + 1 = v.length at h
      omega
    obtain ⟨u, b, hu, hb, huv, hle⟩ := ih v'.length hlen v' rfl
    refine ⟨u, b * adjacentTransposition a, hu, retained_mul hb (retained_swap a ha), ?_,
      strongBruhat_trans hle (right_swap_below v a hd)⟩
    calc
      v = v'.rightAdjacentSwap a := (rightAdjacentSwap_involutive v a).symm
      _ = v' * adjacentTransposition a := rfl
      _ = u * (b * adjacentTransposition a) := by rw [huv, mul_assoc]

end Counting
