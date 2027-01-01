module

public import SchubertCounting.Paper.CountingRankMonk

/-!
# The signed Monk transition

Two successive initial sums differ by a single variable. In the difference of
their Monk operators, only covers incident to that variable survive.
-/

@[expose] public section

namespace Counting.RankExample

open Schubert.FinPermutation
open scoped BigOperators

variable {n : ℕ}

/-- A cover exchanges its two indicated finite positions. -/
def exchange (p : Permutation n) (i j : Fin n) : Permutation n := p * Equiv.swap i j

/-- The Monk operator for the initial sum of the first r variables. -/
def initialTerms (r : ℕ) (p : Permutation n) (f : Permutation n → ℤ) : ℤ :=
  ∑ e : Fin n × Fin n, if gapFree p e.1 e.2 ∧ e.1.val < r ∧ r ≤ e.2.val then
    f (exchange p e.1 e.2) else 0

private theorem initialTerms_eq_cover (cut : Fin (n - 1))
    (p : Permutation n) (f : Permutation n → ℤ) :
    initialTerms (cut.val + 1) p f =
      ∑ y : Permutation n, if Schubert.FinPermutation.MonkCover cut p y then f y else 0 := by
  classical
  unfold initialTerms
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun e _ => exchange p e.1 e.2)
  · intro e he
    have ⟨hg, hl, hr⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ⟨hg.1, by omega, by omega,
      (gapFree_iff_length p hg.1).1 hg⟩, rfl⟩
  · intro e₁ he₁ e₂ he₂ hx
    have h₁ := (Finset.mem_filter.mp he₁).2.1.1
    have h₂ := (Finset.mem_filter.mp he₂).2.1.1
    exact ordered_swap_injective h₁ h₂ (mul_left_cancel hx)
  · intro y hy
    obtain ⟨e, ⟨h, hl, hr, hlen⟩, rfl⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (gapFree_iff_length p h).2 hlen, by omega, by omega⟩, rfl⟩
  · intro e _
    rfl

/-- The initial-sum operator transfers across a Schubert product, including the end cuts. -/
theorem initial_transfer (r : ℕ) (p q w : Permutation n) :
    initialTerms r p (fun y => coefficient y q w) =
      initialTerms r q (fun y => coefficient p y w) := by
  by_cases hr : 0 < r ∧ r < n
  · let cut : Fin (n - 1) := ⟨r - 1, by omega⟩
    have he : cut.val + 1 = r := by dsimp [cut]; omega
    rw [← he, initialTerms_eq_cover, initialTerms_eq_cover, cut_transfer]
  have hzero (p : Permutation n) (f : Permutation n → ℤ) : initialTerms r p f = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [ite_eq_right]
    intro h
    have := e.2.isLt
    omega
  rw [hzero, hzero]

/-- Positive terms of multiplication by the variable at r. -/
def riseTerms (r : Fin n) (p : Permutation n) (f : Permutation n → ℤ) : ℤ :=
  ∑ j : Fin n, if gapFree p r j then f (exchange p r j) else 0

/-- Absolute values of the negative terms of multiplication by the variable at r. -/
def fallTerms (r : Fin n) (p : Permutation n) (f : Permutation n → ℤ) : ℤ :=
  ∑ i : Fin n, if gapFree p i r then f (exchange p i r) else 0

private theorem term_difference (r : Fin n) (p : Permutation n) (f : Permutation n → ℤ)
    (i j : Fin n) :
    (if gapFree p i j ∧ i.val < r.val + 1 ∧ r.val + 1 ≤ j.val
      then f (exchange p i j) else 0) -
      (if gapFree p i j ∧ i.val < r.val ∧ r.val ≤ j.val
        then f (exchange p i j) else 0) =
      (if i = r ∧ gapFree p i j then f (exchange p i j) else 0) -
        (if j = r ∧ gapFree p i j then f (exchange p i j) else 0) := by
  by_cases h : gapFree p i j
  · have hij := h.1
    by_cases hi : i = r
    · subst i
      simp [h, hij.ne', show r.val + 1 ≤ j.val from hij]
    by_cases hj : j = r
    · subst j
      simp [h, hi, show i.val < r.val from hij]
    have he : (i.val < r.val + 1 ∧ r.val + 1 ≤ j.val) ↔ (i.val < r.val ∧ r.val ≤ j.val) := by
      have hi' := Fin.val_ne_of_ne hi
      have hj' := Fin.val_ne_of_ne hj
      omega
    simp only [h, true_and, he, hi, hj, false_and, ite_false, sub_self]
  · simp [h]

/-- The difference of the two initial operators is the signed single-variable operator. -/
theorem initial_difference (r : Fin n) (p : Permutation n) (f : Permutation n → ℤ) :
    initialTerms (r.val + 1) p f - initialTerms r.val p f =
      riseTerms r p f - fallTerms r p f := by
  unfold initialTerms riseTerms fallTerms
  rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  simp_rw [term_difference, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

/-- The signed single-variable Monk operator transfers across the product. -/
theorem signed_transfer (r : Fin n) (p q w : Permutation n) :
    riseTerms r p (fun y => coefficient y q w) - fallTerms r p (fun y => coefficient y q w) =
      riseTerms r q (fun y => coefficient p y w) - fallTerms r q (fun y => coefficient p y w) := by
  rw [← initial_difference, ← initial_difference, initial_transfer, initial_transfer]

/-- The transition follows when the lowered second factor has a unique positive cover. -/
theorem monk_transition (r s : Fin n) (p b w : Permutation n)
    (hcover : gapFree b r s) (hun : ∀ j, gapFree b r j → j = s) :
    coefficient p (exchange b r s) w =
      riseTerms r p (fun y => coefficient y b w) - fallTerms r p (fun y => coefficient y b w) +
        fallTerms r b (fun y => coefficient p y w) := by
  have ht := signed_transfer r p b w
  have hp : riseTerms r b (fun y => coefficient p y w) = coefficient p (exchange b r s) w := by
    unfold riseTerms
    rw [Finset.sum_eq_single s, ite_eq_left hcover]
    · intro j _ hj
      exact ite_eq_right fun hg => hj (hun j hg)
    · simp
  omega

/-- The identity second factor is the base case of the transition recurrence. -/
theorem coefficient_identity (p w : Permutation n) :
    coefficient p 1 w = if p = w then 1 else 0 := by
  simp only [coefficient, FinitaryPerm.ofFinite_one, SchubertPolynomial.structureConst_one_right,
    (FinitaryPerm.ofFinite_injective n).eq_iff]

end Counting.RankExample
