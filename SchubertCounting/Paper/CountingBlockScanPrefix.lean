module

public import SchubertCounting.Paper.CountingBlockInsertionWord

/-! # Restricting a scan to positions before a block boundary -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA

/-- Read a letter on the initial positions of a larger permutation. -/
def castPrefixLetter {m N : ℕ} (hm : m ≤ N) (i : Fin (m - 1)) : Fin (N - 1) :=
  Fin.castLE (Nat.sub_le_sub_right hm 1) i

/-- Read a letter on the first of two consecutive blocks. -/
def castBlockLetter {m n : ℕ} (i : Fin (m - 1)) : Fin (m + n - 1) :=
  castPrefixLetter (Nat.le_add_right m n) i

private theorem letterLeft_castPrefixLetter {m N : ℕ} (hm : m ≤ N) (i : Fin (m - 1)) :
    letterLeft (castPrefixLetter hm i) = Fin.castLE hm (letterLeft i) := rfl

private theorem letterRight_castPrefixLetter {m N : ℕ} (hm : m ≤ N) (i : Fin (m - 1)) :
    letterRight (castPrefixLetter hm i) = Fin.castLE hm (letterRight i) := rfl

private theorem adjSwap_castPrefixLetter {m N : ℕ} (hm : m ≤ N) (i : Fin (m - 1)) (j : Fin m) :
    adjSwap (castPrefixLetter hm i) (Fin.castLE hm j) = Fin.castLE hm (adjSwap i j) := by
  rw [adjSwap, adjSwap, letterLeft_castPrefixLetter, letterRight_castPrefixLetter]
  have hi : Function.Injective (Fin.castLE hm) := fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin N => i.val) h)
  exact (hi.map_swap (letterLeft i) (letterRight i) j).symm

/-- The backwards scan of letters at or beyond a cut preserves the entries in
all positions before the cut. -/
theorem backwardScan_preserves_prefix {n : ℕ} (r : ℕ) (word : List (Fin (n - 1)))
    (hWord : ∀ i ∈ word, r ≤ i.val) (z : Equiv.Perm (Fin n)) (j : Fin n) (hj : j.val < r) :
    (backwardScan word z).1 j = z j := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    have hi := hWord i List.mem_cons_self
    have hL : j ≠ letterLeft i := fun h => by
      have he : j.val = i.val := congrArg Fin.val h
      omega
    have hR : j ≠ letterRight i := fun h => by
      have he : j.val = i.val + 1 := congrArg Fin.val h
      omega
    have hRest := ih (fun i hi => hWord i (List.mem_cons_of_mem _ hi))
    rw [backwardScan_cons, scanStep]
    split_ifs
    · change (backwardScan word z).1 (adjSwap i j) = z j
      rw [adjSwap, Equiv.swap_apply_of_ne_of_ne hL hR]
      exact hRest
    · exact hRest

/-- A scan within a prefix is unchanged by an increasing embedding of its values. -/
theorem backwardScan_castPrefix_agreement {m N : ℕ} (hm : m ≤ N)
    (f : Fin m → Fin N) (hf : StrictMono f) (r : ℕ)
    (word : List (Fin (m - 1))) (hWord : ∀ i ∈ word, (letterRight i).val < r)
    (a : Equiv.Perm (Fin N)) (z : Equiv.Perm (Fin m))
    (hAgree : ∀ j : Fin m, j.val < r → a (Fin.castLE hm j) = f (z j)) :
    (backwardScan (word.map (castPrefixLetter hm)) a).2 = (backwardScan word z).2 ∧
      ∀ j : Fin m, j.val < r →
        (backwardScan (word.map (castPrefixLetter hm)) a).1 (Fin.castLE hm j) =
          f ((backwardScan word z).1 j) := by
  induction word with
  | nil => exact ⟨rfl, hAgree⟩
  | cons i word ih =>
    let A := backwardScan (word.map (castPrefixLetter hm)) a
    let Z := backwardScan word z
    obtain ⟨hChoices, hState⟩ := ih (fun j hj => hWord j (List.mem_cons_of_mem _ hj))
    have hR := hWord i List.mem_cons_self
    have hL : (letterLeft i).val < r := (Nat.lt_succ_self i.val).trans hR
    have hCmp :
        A.1 (letterRight (castPrefixLetter hm i)) <
          A.1 (letterLeft (castPrefixLetter hm i)) ↔
          Z.1 (letterRight i) < Z.1 (letterLeft i) := by
      rw [letterRight_castPrefixLetter, letterLeft_castPrefixLetter,
        show A.1 (Fin.castLE hm (letterRight i)) = f (Z.1 (letterRight i)) from
          hState (letterRight i) hR,
        show A.1 (Fin.castLE hm (letterLeft i)) = f (Z.1 (letterLeft i)) from
          hState (letterLeft i) hL]
      exact hf.lt_iff_lt
    change (scanStep (castPrefixLetter hm i) A).2 = (scanStep i Z).2 ∧
      ∀ j : Fin m, j.val < r →
        (scanStep (castPrefixLetter hm i) A).1 (Fin.castLE hm j) =
          f ((scanStep i Z).1 j)
    by_cases hZ : Z.1 (letterRight i) < Z.1 (letterLeft i)
    · rw [scanStep, ite_eq_left (hCmp.mpr hZ), scanStep, ite_eq_left hZ]
      refine ⟨congrArg (true :: ·) hChoices, ?_⟩
      intro j hj
      change A.1 (adjSwap (castPrefixLetter hm i) (Fin.castLE hm j)) =
        f (Z.1 (adjSwap i j))
      rw [adjSwap_castPrefixLetter]
      apply hState
      rw [adjSwap, Equiv.swap_apply_def]
      split_ifs
      · exact hR
      · exact hL
      · exact hj
    · rw [scanStep, ite_eq_right (fun h => hZ (hCmp.mp h)), scanStep, ite_eq_right hZ]
      exact ⟨congrArg (false :: ·) hChoices, hState⟩

/-- Comparisons inside a prefix of high values give the identical scan in the
original block, including the choices and the restricted final state. -/
theorem backwardScan_castBlock_prefix_agreement {m n : ℕ} (r : ℕ)
    (word : List (Fin (m - 1))) (hWord : ∀ i ∈ word, (letterRight i).val < r)
    (a : Equiv.Perm (Fin (m + n))) (z : Equiv.Perm (Fin m))
    (hAgree : ∀ j : Fin m, j.val < r → a (Fin.castAdd n j) = Fin.addNat (z j) n) :
    (backwardScan (word.map (castBlockLetter (n := n))) a).2 = (backwardScan word z).2 ∧
      ∀ j : Fin m, j.val < r →
        (backwardScan (word.map (castBlockLetter (n := n))) a).1 (Fin.castAdd n j) =
          Fin.addNat ((backwardScan word z).1 j) n :=
  backwardScan_castPrefix_agreement (Nat.le_add_right m n) (fun i => Fin.addNat i n)
    (fun _ _ h => Nat.add_lt_add_right h n) r word hWord a z hAgree

end Counting
