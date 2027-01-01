module

public import SchubertCounting.Paper.CountingChartsBlockRow

/-!
# Records of the backwards scan on an insertion block (recovery of the chart parameters)

On the insertion block `s_{m-1} ⋯ s_i` the backwards scan inspects the positions
`j = i, …, m - 1` in turn. The larger of the current letter and the next one moves to position
`j + 1`, so the running maximum moves right, and an omission at `j` happens exactly when the
letter in position `j + 1` is a new record (`scan_descBlock`). Only the direction that an omission
is a record is used below.
-/

@[expose] public section

namespace Counting

variable {n : ℕ}

/-- The scan of a concatenation scans the second word first. -/
theorem backwardScan_append (u v : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    backwardScan (u ++ v) z = ((backwardScan u (backwardScan v z).1).1,
      (backwardScan u (backwardScan v z).1).2 ++ (backwardScan v z).2) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.cons_append, backwardScan_cons, ih, backwardScan_cons, scanStep, scanStep]
    split_ifs <;> rfl

/-- **The scan of an insertion block.** After scanning `s_{m-1} ⋯ s_{m-c}` from `y`, position
`m` carries the maximum of the letters of `y` in positions `m - c, …, m`, positions above `m`
are unchanged, and the letter `s_{m-1-d}` is omitted only if the letter of `y` in position
`m - d` exceeds all letters of `y` in positions `m - c, …, m - d - 1`. -/
theorem scan_descBlock (y : Equiv.Perm (Fin n)) (c : ℕ) : ∀ (m : Fin n) (hc : c ≤ m.val),
    (∃ t : Fin n, m.val - c ≤ t.val ∧ t.val ≤ m.val ∧
        (backwardScan (descBlock m c hc) y).1 m = y t) ∧
      (∀ t : Fin n, m.val - c ≤ t.val → t.val ≤ m.val →
        y t ≤ (backwardScan (descBlock m c hc) y).1 m) ∧
      (∀ k : Fin n, m.val < k.val → (backwardScan (descBlock m c hc) y).1 k = y k) ∧
      ∀ d (hd : d < (backwardScan (descBlock m c hc) y).2.length),
        (backwardScan (descBlock m c hc) y).2[d] = false →
          ∀ t : Fin n, m.val - c ≤ t.val → t.val < m.val - d →
            y t < y ⟨m.val - d, by omega⟩ := by
  induction c with
  | zero =>
    intro m hc
    refine ⟨⟨m, by omega, le_rfl, rfl⟩, fun t h1 h2 => ?_, fun k _ => rfl, fun d hd => ?_⟩
    · have : t = m := Fin.ext (by omega)
      subst this; rfl
    · simp [descBlock, backwardScan] at hd
  | succ c ih =>
    intro m hc
    set m' : Fin n := ⟨m.val - 1, by omega⟩
    obtain ⟨⟨t₀, h₁, h₂, h₀⟩, hmax, hfix, hch⟩ := ih m' (by simp [m']; omega)
    have hR : letterRight (⟨m.val - 1, by omega⟩ : Fin (n - 1)) = m := by
      ext; simp [letterRight]; omega
    have hL : letterLeft (⟨m.val - 1, by omega⟩ : Fin (n - 1)) = m' := rfl
    have hm : (backwardScan (descBlock m' c (by simp [m']; omega)) y).1 m = y m :=
      hfix m (by simp [m']; omega)
    have hsw : adjSwap (⟨m.val - 1, by omega⟩ : Fin (n - 1)) = Equiv.swap m' m := by
      rw [adjSwap, hL, hR]
    have hm'm : m' ≠ m := by simp [Fin.ext_iff, m']; omega
    rw [descBlock_succ m c hc, backwardScan_cons, scanStep, hR, hL]
    set w := (backwardScan (descBlock m' c (by simp [m']; omega)) y).1
    split_ifs with hlt
    · -- selected: the maximum moves to position `m`
      simp only [Equiv.Perm.mul_apply, hsw, Equiv.swap_apply_right]
      refine ⟨⟨t₀, by simp [m'] at h₁; omega, by simp [m'] at h₂; omega, h₀⟩,
        fun t ht1 ht2 => ?_, fun k hk => ?_, fun d hd hfalse => ?_⟩
      · rcases Nat.lt_or_ge t.val m.val with h | h
        · exact hmax t (by simp [m']; omega) (by simp [m']; omega)
        · have : t = m := Fin.ext (by omega)
          subst this
          rw [← hm]; exact hlt.le
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, m']; omega)
          (by intro e; subst e; omega)]
        exact hfix k (by simp [m']; omega)
      · cases d with
        | zero => simp at hfalse
        | succ d =>
          intro t ht1 ht2
          have := hch d (by simpa using hd) (by simpa using hfalse) t (by simp [m']; omega)
            (by simp [m']; omega)
          convert this using 3
          simp [m']; omega
    · -- omitted: the letter in position `m` is a new record
      push Not at hlt
      refine ⟨⟨m, by omega, le_rfl, hm⟩, fun t ht1 ht2 => ?_, fun k hk => hfix k
        (by simp [m']; omega), fun d hd hfalse => ?_⟩
      · rcases Nat.lt_or_ge t.val m.val with h | h
        · rw [hm]
          exact (hmax t (by simp [m']; omega) (by simp [m']; omega)).trans (hm ▸ hlt)
        · have : t = m := Fin.ext (by omega)
          subst this; rw [hm]
      · cases d with
        | zero =>
          intro t ht1 ht2
          have hle := (hmax t (by simp [m']; omega) (by simp [m']; omega)).trans (hm ▸ hlt)
          refine lt_of_le_of_ne (by simpa using hle) fun e => ?_
          have := y.injective e
          rw [Fin.ext_iff] at this
          simp at this; omega
        | succ d =>
          intro t ht1 ht2
          have := hch d (by simpa using hd) (by simpa using hfalse) t (by simp [m']; omega)
            (by simp [m']; omega)
          convert this using 3
          simp [m']; omega

end Counting
