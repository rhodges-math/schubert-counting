module

public import SchubertCounting.Paper.CountingWitnessCode

/-!
# The code of a pair has `O(n⁴ log(n+1))` bits

The integers of a pair `(L, j)` (§6.4) are `N` anchor indices, each at most `N`; the `ℓ(w)²`
shifted entries of `𝓔`, each in `[1, 2M + 1]`; and `j ≤ |det 𝓔| ≤ ℓ(w)! M^ℓ(w)`. Since
`M ≤ N ≤ n²` and `ℓ(w) ≤ N`, each of the first `N + ℓ(w)²` integers has `O(log(n+1))` binary
digits and `j` has `O(n² log(n+1))`, so the code of the pair has `O(n⁴ log(n+1))` bits before
padding.

* `numLower_le_mul_self`: `N ≤ n²`.
* `length_labelBits_le_log`: for `n ≥ 1`, the code of a pair has at most `40 n⁴ log₂(n+1)` bits.
-/

@[expose] public section

namespace Counting.Witness

open Encodings

variable {n d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}

/-- `N ≤ n²`: the lower positions are pairs of indices. -/
theorem numLower_le_mul_self (n : ℕ) : numLower n ≤ n * n := by
  have h := Fintype.card_le_of_injective (fun e : LowerPos n => e.1) Subtype.val_injective
  simpa [numLower] using h

/-- The code of a list of integers is the concatenation of their codes. -/
theorem length_positiveListCode_append (l₁ l₂ : List ℕ) :
    (positiveListCode (l₁ ++ l₂)).length =
      (positiveListCode l₁).length + (positiveListCode l₂).length := by
  simp only [positiveListCode, List.flatMap_append, List.length_append]

/-- A number below `2^k` has at most `k` binary digits. -/
theorem size_le_of_lt {m k : ℕ} (h : m < 2 ^ k) : m.size ≤ k := Nat.size_le.2 h

/-- **The code of a pair has `O(n⁴ log(n+1))` bits** (§6.4): for `n ≥ 1`, at most
`40 n⁴ log₂(n+1)`. -/
theorem length_labelBits_le_log (hn : 1 ≤ n) (hL : L.IsLabel z) {j : ℕ} (hj : j ≤ L.weight) :
    (labelBits L j).length ≤ 40 * n ^ 4 * Nat.log 2 (n + 1) := by
  set N := numLower n with hNdef
  set ℓ := Nat.log 2 (n + 1) with hℓdef
  have hℓ1 : 1 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hnP : n + 1 < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hNn : N ≤ n * n := numLower_le_mul_self n
  have hd : d ≤ N := dim_le hL
  have hM : Fintype.card (AllowedPos z) ≤ N := by rw [card_allowed_eq hL]; omega
  -- `N < 2^(2ℓ+2)`.
  have hP2 : n * n < 2 ^ (2 * ℓ + 2) := by
    have : n * n < 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := Nat.mul_lt_mul'' (by omega) (by omega)
    calc n * n < 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := this
      _ = 2 ^ (2 * ℓ + 2) := by rw [← pow_add]; ring_nf
  have hN2 : N < 2 ^ (2 * ℓ + 2) := lt_of_le_of_lt hNn hP2
  -- The anchor indices.
  have hA : ∀ v ∈ (List.range N).map (fun e => anchorIdx L.anchor e + 1), v.size ≤ 4 * ℓ := by
    intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨e, he, rfl⟩ := hv
    have := anchorIdx_lt L.anchor he
    exact (size_le_of_lt (by omega : anchorIdx L.anchor e + 1 < 2 ^ (2 * ℓ + 2))).trans
      (by omega)
  -- The shifted entries.
  have hB : ∀ v ∈ (List.range (d * d)).map
      (fun t => (rowMajor L.exponentMatrix t + shift n d).toNat), v.size ≤ 5 * ℓ := by
    intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨t, -, rfl⟩ := hv
    have h := shifted_entry hL t
    have h4 : (rowMajor L.exponentMatrix t + shift n d).toNat ≤ 2 * (numLower n - d) + 1 := by
      omega
    have h5 : 2 * N + 1 < 2 ^ (2 * ℓ + 3) := by rw [pow_succ]; omega
    exact (size_le_of_lt (by omega : (rowMajor L.exponentMatrix t + shift n d).toNat <
      2 ^ (2 * ℓ + 3))).trans (by omega)
  -- The index `j`.
  have hC : ∀ v ∈ [j], v.size ≤ 8 * ℓ * (n * n) + 1 := by
    intro v hv
    rw [List.mem_singleton] at hv
    rw [hv]
    have hw := weight_le_pow hL
    have hdm : d * Fintype.card (AllowedPos z) < 2 ^ (8 * ℓ) := by
      have h1 : d * Fintype.card (AllowedPos z) ≤ N * N := Nat.mul_le_mul hd hM
      have h2 : N * N < 2 ^ (2 * ℓ + 2) * 2 ^ (2 * ℓ + 2) := Nat.mul_lt_mul'' hN2 hN2
      have h3 : 2 ^ (2 * ℓ + 2) * 2 ^ (2 * ℓ + 2) ≤ 2 ^ (8 * ℓ) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    set K := d * (d * Fintype.card (AllowedPos z)).size
    have hK : K ≤ 8 * ℓ * (n * n) := by
      have h1 : (d * Fintype.card (AllowedPos z)).size ≤ 8 * ℓ := size_le_of_lt hdm
      calc K ≤ (n * n) * (8 * ℓ) := Nat.mul_le_mul (hd.trans hNn) h1
        _ = 8 * ℓ * (n * n) := by ring
    have h0 := Nat.two_pow_pos K
    have h1 : j.size ≤ K + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
    omega
  have lA := length_listCode_le _ _ hA
  have lB := length_listCode_le _ _ hB
  have lC := length_listCode_le _ _ hC
  simp only [List.length_map, List.length_range, List.length_singleton] at lA lB lC
  have hlen : (labelBits L j).length =
      (positiveListCode ((List.range N).map (fun e => anchorIdx L.anchor e + 1))).length +
        (positiveListCode ((List.range (d * d)).map
          (fun t => (rowMajor L.exponentMatrix t + shift n d).toNat))).length +
          (positiveListCode [j]).length := by
    rw [labelBits, labelNums, length_positiveListCode_append, length_positiveListCode_append]
  -- Each part is at most a multiple of `n⁴ ℓ`.
  have hn2 : n * n ≤ n ^ 4 := by
    have : n * n * 1 ≤ n * n * (n * n) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2
      (by positivity))
    calc n * n = n * n * 1 := by ring
      _ ≤ n * n * (n * n) := this
      _ = n ^ 4 := by ring
  have hdd : d * d ≤ n ^ 4 := by
    calc d * d ≤ (n * n) * (n * n) := Nat.mul_le_mul (hd.trans hNn) (hd.trans hNn)
      _ = n ^ 4 := by ring
  have pA : N * (2 * (4 * ℓ) + 1) ≤ n ^ 4 * (9 * ℓ) :=
    Nat.mul_le_mul (hNn.trans hn2) (by omega)
  have pB : d * d * (2 * (5 * ℓ) + 1) ≤ n ^ 4 * (11 * ℓ) := Nat.mul_le_mul hdd (by omega)
  have pC : 1 * (2 * (8 * ℓ * (n * n) + 1) + 1) ≤ n ^ 4 * (19 * ℓ) := by
    have h1 : 8 * ℓ * (n * n) ≤ n ^ 4 * (8 * ℓ) := by
      calc 8 * ℓ * (n * n) = (n * n) * (8 * ℓ) := by ring
        _ ≤ n ^ 4 * (8 * ℓ) := Nat.mul_le_mul_right _ hn2
    have h2 : 1 ≤ n ^ 4 * ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  calc (labelBits L j).length ≤ n ^ 4 * (9 * ℓ) + n ^ 4 * (11 * ℓ) + n ^ 4 * (19 * ℓ) := by omega
    _ ≤ 40 * n ^ 4 * ℓ := by nlinarith [Nat.zero_le (n ^ 4 * ℓ)]

end Counting.Witness
