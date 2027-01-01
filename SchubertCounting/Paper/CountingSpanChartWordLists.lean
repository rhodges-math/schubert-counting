module

public import SchubertCounting.Paper.CountingValuedChartPath

/-! # Tracking chart omissions when a word is extended -/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {m : ℕ} {K : Type*}

/-- Omission coefficients split at a concatenation, skipping over all parameters consumed
by the first part. -/
theorem omissionCoeffs_append (s t : List DeodharStep) (q : ℕ → K) :
    omissionCoeffs (s ++ t) q =
      omissionCoeffs s q ++ omissionCoeffs t (fun i => q (i + deodharCount s)) := by
  induction s generalizing q with
  | nil => simp [omissionCoeffs, deodharCount]
  | cons a s ih =>
    cases a <;> simp [omissionCoeffs, ih, deodharCount, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]

variable [DivisionRing K]

/-- Nonvanishing at omissions splits at a concatenation with the same parameter offset. -/
theorem deodharStayNonzero_append_iff (s t : List DeodharStep) (q : ℕ → K) :
    DeodharStayNonzero (s ++ t) q ↔
      DeodharStayNonzero s q ∧ DeodharStayNonzero t (fun i => q (i + deodharCount s)) := by
  induction s generalizing q with
  | nil => simp [DeodharStayNonzero, deodharCount]
  | cons a s ih =>
    cases a <;> simp [DeodharStayNonzero, ih, deodharCount, and_assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]

/-- A reduced word ending in a letter has a reduced prefix and an ascent there. -/
theorem chartReduced_snoc {w : List (Fin m)} {i : Fin m}
    (h : (permutationCoxeterSystem (m + 1)).IsReduced (w ++ [i])) :
    (permutationCoxeterSystem (m + 1)).IsReduced w ∧
      wordPerm (n := m + 1) w (letterLeft (n := m + 1) i) <
        wordPerm (n := m + 1) w (letterRight (n := m + 1) i) := by
  let cs := permutationCoxeterSystem (m + 1)
  have h' : cs.IsReduced (w ++ [i]) := h
  have hp : cs.IsReduced w := by simpa using h'.take w.length
  have ha : ¬cs.IsRightDescent (cs.wordProd w) i := by
    rw [cs.not_isRightDescent_iff, hp.eq]
    simpa only [cs.wordProd_append, cs.wordProd_singleton, List.length_append,
      List.length_singleton] using h'.eq
  refine ⟨hp, ?_⟩
  rw [wordProd_eq_wordPerm, isRightDescent_iff_letters] at ha
  have he : (wordPerm (n := m + 1) w) (letterLeft (n := m + 1) i) ≠
      (wordPerm (n := m + 1) w) (letterRight (n := m + 1) i) :=
    fun e => letterLeft_ne_letterRight (n := m + 1) i ((wordPerm (n := m + 1) w).injective e)
  exact lt_of_le_of_ne (le_of_not_gt ha) he

end Counting
