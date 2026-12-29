import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Size

/-!
# Enough small primes

For `l ≥ 1`, the binomial coefficient `C(2l, l) ≥ 2^l` is divisible by each prime `p₀` to
exponent at most `⌊log_{p₀}(2l)⌋`, by the factorial formula. Thus there are at least
`l / log₂(2l)` primes up to `2l`.
* `two_pow_le_centralBinom`, `centralBinom_le_pow_card`: `2^l ≤ C(2l, l) ≤ (2l)^{π(2l)}`;
* `lt_card_primes`: `K < π(2l)` when `(2l)^K < 2^l`;
* `lt_prod_primesBelow`: **the primes below `primeLimit K = 8(K+1)² + 1` have product above
  `T`** for `T < 2^K`; the bound is polynomial in `K`.
-/

namespace Counting

open Nat Finset

/-- The primes below `L`. -/
def primesBelow (L : ℕ) : Finset ℕ := (range L).filter Nat.Prime

/-- The members of `primesBelow L` are prime. -/
theorem prime_of_mem_primesBelow {L p : ℕ} (h : p ∈ primesBelow L) : p.Prime :=
  (mem_filter.1 h).2

/-- `2^l ≤ C(2l, l)`. -/
theorem two_pow_le_centralBinom (l : ℕ) : 2 ^ l ≤ centralBinom l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have h4 := four_pow_le_two_mul_self_mul_centralBinom l hl
  have h2 : 2 * l ≤ 2 ^ l := by
    have := Nat.lt_two_pow_self (n := l)
    calc 2 * l ≤ 2 * 2 ^ (l - 1) := by
          have : l ≤ 2 ^ (l - 1) := by
            have h := Nat.lt_two_pow_self (n := l - 1)
            omega
          omega
      _ = 2 ^ l := by rw [← pow_succ']; congr 1; omega
  have hpow : 4 ^ l = 2 ^ l * 2 ^ l := by rw [← mul_pow]; norm_num
  rw [hpow] at h4
  exact Nat.le_of_mul_le_mul_left (h4.trans (Nat.mul_le_mul_right _ h2)) (by positivity)

/-- `C(2l, l) ≤ (2l)^{π(2l)}`: each prime power factor is at most `2l`. -/
theorem centralBinom_le_pow_card {l : ℕ} (hl : 0 < l) :
    centralBinom l ≤ (2 * l) ^ (primesBelow (2 * l + 1)).card := by
  conv_lhs => rw [← prod_pow_factorization_centralBinom l]
  rw [primesBelow, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_le_prod fun p _ => ?_
  split_ifs with hp
  · exact pow_factorization_choose_le (by omega)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]

/-- **There are more than `K` primes up to `2l`** when `(2l)^K < 2^l`. -/
theorem lt_card_primes {l K : ℕ} (hl : 0 < l) (h : (2 * l) ^ K < 2 ^ l) :
    K < (primesBelow (2 * l + 1)).card := by
  by_contra hle
  push Not at hle
  have h1 := (two_pow_le_centralBinom l).trans (centralBinom_le_pow_card hl)
  have h2 : (2 * l) ^ (primesBelow (2 * l + 1)).card ≤ (2 * l) ^ K :=
    Nat.pow_le_pow_right (by omega) hle
  omega

/-- A product of primes is at least `2` to their number. -/
theorem two_pow_card_le_prod (L : ℕ) : 2 ^ (primesBelow L).card ≤ ∏ p ∈ primesBelow L, p := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun p hp => (prime_of_mem_primesBelow hp).two_le

/-- `8k² ≤ 16^k`. -/
theorem eight_mul_sq_le (k : ℕ) (hk : 1 ≤ k) : 8 * k ^ 2 ≤ 16 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · norm_num
    · have := ih hk0
      have h : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
      calc 8 * (k + 1) ^ 2 ≤ 8 * (4 * k ^ 2) := Nat.mul_le_mul_left _ h
        _ = 4 * (8 * k ^ 2) := by ring
        _ ≤ 4 * 16 ^ k := Nat.mul_le_mul_left _ this
        _ ≤ 16 ^ (k + 1) := by rw [pow_succ]; omega

/-- The bound on the primes used for targets below `2^K`. -/
def primeLimit (K : ℕ) : ℕ := 8 * (K + 1) ^ 2 + 1

/-- **The primes below `primeLimit K` have product above `T`** for `T < 2^K`. -/
theorem lt_prod_primesBelow {T K : ℕ} (hT : T < 2 ^ K) :
    T < ∏ p ∈ primesBelow (primeLimit K), p := by
  set k := K + 1
  have hk : 1 ≤ k := by omega
  have hl : 0 < 4 * k ^ 2 := by positivity
  have hlim : primeLimit K = 2 * (4 * k ^ 2) + 1 := by rw [primeLimit]; ring
  have hpow : (2 * (4 * k ^ 2)) ^ K < 2 ^ (4 * k ^ 2) := by
    calc (2 * (4 * k ^ 2)) ^ K = (8 * k ^ 2) ^ K := by ring_nf
      _ ≤ (16 ^ k) ^ K := Nat.pow_le_pow_left (eight_mul_sq_le k hk) _
      _ = 2 ^ (4 * (k * K)) := by rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      _ < 2 ^ (4 * k ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by
          have : k * K < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          nlinarith)
  have hcard := lt_card_primes hl hpow
  rw [← hlim] at hcard
  calc T < 2 ^ K := hT
    _ ≤ 2 ^ (primesBelow (primeLimit K)).card := Nat.pow_le_pow_right (by norm_num) hcard.le
    _ ≤ _ := two_pow_card_le_prod _

end Counting
