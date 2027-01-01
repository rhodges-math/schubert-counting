module

public import SchubertCounting.Paper.CountingPrimeList
public import SchubertCounting.LinearProgramming.Vectors.Search

/-!
# Consecutive primes up to a product threshold

The exclusive bound on the prime values is the least one at which their product exceeds the
threshold. The Chebyshev bound in `CountingPrimeList` supplies a polynomial search range.
-/

@[expose] public section

namespace Counting

open Finset LinearProgramming

/-- Product of all primes strictly below a given bound. -/
def primeProduct (c : ℕ) : ℕ := ∏ p ∈ primesBelow c, p

/-- Least exclusive bound giving prime product above the threshold, up to the search cap. -/
def primePrefix (T c : ℕ) : ℕ := firstIdx (fun j => T < primeProduct j) c

/-- The cutoff is at most the search cap. -/
theorem primePrefix_le (T c : ℕ) : primePrefix T c ≤ c :=
  firstIdx_le

/-- The product at any earlier cutoff does not exceed the threshold. -/
theorem primeProduct_le_of_lt_prefix {T c j : ℕ} (hj : j < primePrefix T c) :
    primeProduct j ≤ T :=
  Nat.le_of_not_gt (not_of_lt_firstIdx (p := fun i => T < primeProduct i) hj)

/-- The product at the cutoff exceeds the threshold if the search cap suffices. -/
theorem lt_primeProduct_prefix {T c : ℕ} (hc : T < primeProduct c) :
    T < primeProduct (primePrefix T c) := by
  rcases (primePrefix_le T c).lt_or_eq with h | h
  · exact firstIdx_spec h
  · rwa [h]

private theorem primesBelow_succ (c : ℕ) :
    primesBelow (c + 1) = if c.Prime then insert c (primesBelow c) else primesBelow c := by
  simp only [primesBelow, range_add_one, filter_insert]

private theorem primePrefix_pos {T c : ℕ} (hT : 1 ≤ T) (hc : T < primeProduct c) :
    0 < primePrefix T c := by
  by_contra! h
  have hp : primePrefix T c = 0 := by omega
  have hprod := lt_primeProduct_prefix hc
  simp [hp, primeProduct, primesBelow] at hprod
  omega

/-- For a threshold at least one, the cutoff is one more than the final prime. -/
theorem primePrefix_last_prime {T c : ℕ} (hT : 1 ≤ T) (hc : T < primeProduct c) :
    (primePrefix T c - 1).Prime := by
  have hp := primePrefix_pos hT hc
  have he : primePrefix T c - 1 + 1 = primePrefix T c := by omega
  have hprev := primeProduct_le_of_lt_prefix (T := T) (c := c)
    (j := primePrefix T c - 1) (by omega)
  have hprod := lt_primeProduct_prefix hc
  by_contra hnp
  rw [primeProduct, ← he, primesBelow_succ, ite_eq_right hnp] at hprod
  exact (not_lt_of_ge hprev) hprod

/-- At most `K` consecutive primes are needed for a positive threshold below `2^K`. -/
theorem card_primePrefix_le {T c K : ℕ} (hT : 1 ≤ T) (hc : T < primeProduct c)
    (hK : T < 2 ^ K) : (primesBelow (primePrefix T c)).card ≤ K := by
  have hp := primePrefix_pos hT hc
  have he : primePrefix T c - 1 + 1 = primePrefix T c := by omega
  let j := primePrefix T c - 1
  have hj : j < primePrefix T c := by dsimp [j]; omega
  have hmem : j ∉ primesBelow j := by simp [primesBelow]
  have hprev := (two_pow_card_le_prod j).trans (primeProduct_le_of_lt_prefix hj)
  have hcard := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (hprev.trans_lt hK)
  have hstep : primesBelow (primePrefix T c) = insert j (primesBelow j) := by
    have he' : j + 1 = primePrefix T c := he
    rw [← he', primesBelow_succ, ite_eq_left (primePrefix_last_prime hT hc)]
  rw [hstep, card_insert_of_notMem hmem]
  omega

end Counting
