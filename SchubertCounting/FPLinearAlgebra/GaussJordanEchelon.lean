module

public import SchubertCounting.FPLinearAlgebra.GaussJordan

/-!
# The reduced echelon form produced by Gauss–Jordan elimination

After the columns before `c` are processed, the matrix is in reduced echelon form on them
(`FPLinearAlgebra.EchInv`): there are `r` pivot columns `pc 0 < ⋯ < pc (r - 1) < c`, column
`pc k` is the `k`-th unit vector, row `k` vanishes before `pc k`, and the rows from `r` on vanish
on the columns before `c`. Every step keeps this form with one more column
(`FPLinearAlgebra.echInv_gjCol`), so the run ends in reduced echelon form
(`FPLinearAlgebra.echInv_gjRun`). The number of pivots is then `rowStart` of the result
(`FPLinearAlgebra.rowStart_eq`).

## Main definitions

* `FPLinearAlgebra.EchInv M m c r pc`: reduced echelon form on the columns before `c`.

## Main results

* `FPLinearAlgebra.echInv_gjRun`: the run is in reduced echelon form.
* `FPLinearAlgebra.rowStart_eq`: the pivot count is the first row vanishing before `c`.
-/

@[expose] public section

namespace FPLinearAlgebra

open LinearProgramming Finset

/-- A search stops at `r` when the property fails below `r` and holds at `r` (if `r < n`). -/
theorem firstIdx_eq_of {p : ℕ → Prop} [DecidablePred p] {n r : ℕ} (hrn : r ≤ n)
    (hbelow : ∀ k < r, ¬ p k) (hat : r < n → p r) : firstIdx p n = r := by
  apply le_antisymm
  · rcases Nat.lt_or_ge r n with h | h
    · by_contra hc
      exact not_of_lt_firstIdx (p := p) (n := n) (by omega) (hat h)
    · exact (firstIdx_le).trans h
  · by_contra hc
    have hlt : firstIdx p n < n := by omega
    exact hbelow _ (by omega) (firstIdx_spec hlt)

variable {K : Type*} [Field K]

/-- **Reduced echelon form on the columns before `c`**, with `r` pivots in the columns
`pc 0 < ⋯ < pc (r - 1)`. -/
structure EchInv (M : ℕ → ℕ → K) (m c r : ℕ) (pc : ℕ → ℕ) : Prop where
  r_le : r ≤ m
  pc_lt : ∀ k < r, pc k < c
  pc_mono : ∀ k l, k < l → l < r → pc k < pc l
  unit : ∀ k < r, ∀ a < m, M a (pc k) = if a = k then 1 else 0
  lead : ∀ k < r, ∀ b < pc k, M k b = 0
  low : ∀ a, r ≤ a → a < m → ∀ b < c, M a b = 0

/-- Before any column is processed, every matrix is in reduced echelon form. -/
theorem echInv_zero (M : ℕ → ℕ → K) (m : ℕ) (pc : ℕ → ℕ) : EchInv M m 0 0 pc where
  r_le := Nat.zero_le m
  pc_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  pc_mono := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  unit := fun _ h => absurd h (Nat.not_lt_zero _)
  lead := fun _ h => absurd h (Nat.not_lt_zero _)
  low := fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)

variable [DecidableEq K]

/-- In reduced echelon form the number of pivots is the first row vanishing before `c`. -/
theorem rowStart_eq {M : ℕ → ℕ → K} {m c r : ℕ} {pc : ℕ → ℕ} (h : EchInv M m c r pc) :
    rowStart M m c = r := by
  refine firstIdx_eq_of h.r_le (fun k hk hz => ?_) fun hr b hb => h.low r le_rfl hr b hb
  have h1 := h.unit k hk k (by have := h.r_le; omega)
  rw [ite_eq_left rfl, hz _ (h.pc_lt k hk)] at h1
  exact zero_ne_one h1

omit [DecidableEq K] in
/-- The step without a pivot: column `c` vanishes on the rows from `r` on. -/
theorem echInv_skip {M : ℕ → ℕ → K} {m c r : ℕ} {pc : ℕ → ℕ} (h : EchInv M m c r pc)
    (hz : ∀ a, r ≤ a → a < m → M a c = 0) : EchInv M m (c + 1) r pc where
  r_le := h.r_le
  pc_lt k hk := by have := h.pc_lt k hk; omega
  pc_mono := h.pc_mono
  unit := h.unit
  lead := h.lead
  low a ha1 ha2 b hb := by
    rcases Nat.lt_or_ge b c with hbc | hbc
    · exact h.low a ha1 ha2 b hbc
    · rw [show b = c by omega]; exact hz a ha1 ha2

/-- The exchange does not move an index below `r` when `r ≤ i`. -/
theorem swapIdx_of_lt {r i k : ℕ} (hk : k < r) (hri : r ≤ i) : swapIdx r i k = k :=
  swapIdx_of_ne (by omega) (by omega)

/-- The exchange of `r ≤ i` maps an index `a ≥ r` to an index `≥ r`. -/
theorem le_swapIdx {r i a : ℕ} (ha : r ≤ a) (hri : r ≤ i) : r ≤ swapIdx r i a := by
  unfold swapIdx
  split_ifs <;> omega

/-- **The step with a pivot** `M i c ≠ 0`, `r ≤ i < m`: one more pivot, in column `c`. -/
theorem echInv_step {M : ℕ → ℕ → K} {m c r i : ℕ} {pc : ℕ → ℕ} (h : EchInv M m c r pc)
    (hri : r ≤ i) (him : i < m) (hp : M i c ≠ 0) :
    EchInv (gjStep M r i c) m (c + 1) (r + 1) (fun k => if k = r then c else pc k) := by
  have hrm : r < m := by omega
  have hlow_i : ∀ b < c, M i b = 0 := h.low i hri him
  refine ⟨by omega, fun k hk => ?_, fun k l hkl hl => ?_, fun k hk a ha => ?_,
    fun k hk b hb => ?_, fun a ha1 ha2 b hb => ?_⟩
  · split_ifs
    · omega
    · have := h.pc_lt k (by omega); omega
  · have hk : k ≠ r := by omega
    rw [ite_eq_right hk]
    split_ifs with hlr
    · exact h.pc_lt k (by omega)
    · exact h.pc_mono k l hkl (by omega)
  · by_cases hkr : k = r
    · subst hkr
      simp only [ite_true, gjStep]
      split_ifs with har
      · exact div_self hp
      · rw [div_self hp, mul_one, sub_self]
    · have hk' : k < r := by omega
      simp only [ite_eq_right hkr, gjStep]
      have hi0 : M i (pc k) = 0 := by
        rw [h.unit k hk' i him, ite_eq_right (by omega)]
      rw [hi0, zero_div]
      split_ifs with har hak hak
      · omega
      · rfl
      · rw [mul_zero, sub_zero, h.unit k hk' _ (swapIdx_lt hrm him ha), ite_eq_left]
        rw [hak]; exact swapIdx_of_lt hk' hri
      · rw [mul_zero, sub_zero, h.unit k hk' _ (swapIdx_lt hrm him ha), ite_eq_right]
        intro hs
        apply hak
        have := congrArg (swapIdx r i) hs
        rwa [swapIdx_swapIdx, swapIdx_of_lt hk' hri] at this
  · by_cases hkr : k = r
    · subst hkr
      simp only [ite_true] at hb
      simp only [gjStep, ite_true, hlow_i b hb, zero_div]
    · have hk' : k < r := by omega
      simp only [ite_eq_right hkr] at hb
      have hbc : b < c := lt_trans hb (h.pc_lt k hk')
      simp only [gjStep, ite_eq_right hkr, swapIdx_of_lt hk' hri, h.lead k hk' b hb, hlow_i b hbc,
        zero_div, mul_zero, sub_zero]
  · have har : a ≠ r := by omega
    simp only [gjStep, ite_eq_right har]
    rcases Nat.lt_or_ge b c with hbc | hbc
    · rw [h.low _ (le_swapIdx (by omega) hri) (swapIdx_lt hrm him ha2) b hbc, hlow_i b hbc,
        zero_div, mul_zero, sub_zero]
    · rw [show b = c by omega, div_self hp, mul_one, sub_self]

/-- **Processing a column keeps the reduced echelon form**, with one more column. -/
theorem echInv_gjCol {M : ℕ → ℕ → K} {m c r : ℕ} {pc : ℕ → ℕ} (h : EchInv M m c r pc) :
    ∃ r' pc', EchInv (gjCol m c M) m (c + 1) r' pc' := by
  unfold gjCol
  split_ifs with hp
  · obtain ⟨h1, h2⟩ := pivRow_spec hp
    rw [rowStart_eq h] at h1 ⊢
    exact ⟨_, _, echInv_step h h1 hp h2⟩
  · refine ⟨r, pc, echInv_skip h fun a ha1 ha2 => ?_⟩
    by_contra hne
    have : pivRow M m c < m := by
      unfold pivRow
      exact firstIdx_lt_iff.mpr ⟨a, ha2, by rw [rowStart_eq h]; exact ⟨ha1, hne⟩⟩
    exact hp this

/-- **The run ends in reduced echelon form.** -/
theorem echInv_gjRun (M : ℕ → ℕ → K) (m n : ℕ) :
    ∃ r pc, EchInv (gjRun m n M) m n r pc := by
  unfold gjRun
  induction n with
  | zero => exact ⟨0, id, echInv_zero M m id⟩
  | succ n ih =>
    obtain ⟨r, pc, h⟩ := ih
    rw [loopN_succ]
    exact echInv_gjCol h

end FPLinearAlgebra
