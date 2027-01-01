module

public import SchubertCounting.Paper.CountingConsistencyTestFPBase

/-!
# The acceptance rule is polynomial-time

* `ordLe_fpPred`, `ordEq_fpPred`: comparing the orders returned at two primes;
* `coeffBound_wordFn`: `2B₀` as a word;
* `selRule_fpPred`: **the acceptance rule `SelRule` is a polynomial-time test** when the test at
  one prime is.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming Finset

variable {g : List Bool → List Bool} {Y : List Bool → List Bool} {P Q N : List Bool → ℕ}

/-- The positive part of the order output at a prime is below a power of two. -/
theorem ordPos_lt (o : List Bool) :
    Nat.fromBitsLE (pairFst (pairFst o.tail)) < 2 ^ o.length :=
  (fromBitsLE_lt _).trans_le (Nat.pow_le_pow_right two_pos ((pairFst_length_le _).trans
    ((pairFst_length_le _).trans (by rw [List.length_tail]; omega))))

/-- The negative part of the order output at a prime is below a power of two. -/
theorem ordNeg_lt (o : List Bool) :
    Nat.fromBitsLE (pairSnd (pairFst o.tail)) < 2 ^ o.length :=
  (fromBitsLE_lt _).trans_le (Nat.pow_le_pow_right two_pos ((pairSnd_length_le _).trans
    ((pairFst_length_le _).trans (by rw [List.length_tail]; omega))))

/-- Comparing the orders returned at two primes. -/
theorem ordLe_fpPred (hg : g ∈ FP) (hY : Y ∈ FP) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    FPPred fun z => primeOrd (primeOut g (Y z) (P z)) ≤ primeOrd (primeOut g (Y z) (Q z)) := by
  set W : List Bool → ℕ := fun z =>
    (primeOut g (Y z) (P z)).length + (primeOut g (Y z) (Q z)).length + 2
  have hW : UnaryFn W := ((UnaryFn.length (primeOut_mem_FP hg hY hP)).add
    (UnaryFn.length (primeOut_mem_FP hg hY hQ))).add (UnaryFn.const 2)
  have hl1 : ∀ z, (primeOut g (Y z) (P z)).length ≤ W z := fun z => by simp only [W]; omega
  have hl2 : ∀ z, (primeOut g (Y z) (Q z)).length ≤ W z := fun z => by simp only [W]; omega
  have hv := (ordPos_wordFn hW hg hY hP hl1).add (ordNeg_wordFn hW hg hY hQ hl2)
  have hw := (ordPos_wordFn hW hg hY hQ hl2).add (ordNeg_wordFn hW hg hY hP hl1)
  refine (FPPred.le_of_wordFn hv hw fun z => ?_).of_iff fun z => by
    simp only [primeOrd]; constructor <;> intro h <;> linarith
  have a1 := ordPos_lt (primeOut g (Y z) (P z))
  have b1 := ordNeg_lt (primeOut g (Y z) (P z))
  have a2 := ordPos_lt (primeOut g (Y z) (Q z))
  have b2 := ordNeg_lt (primeOut g (Y z) (Q z))
  set l1 := (primeOut g (Y z) (P z)).length
  set l2 := (primeOut g (Y z) (Q z)).length
  have h1 : (2 : ℤ) ^ l1 ≤ 2 ^ (l1 + l2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℤ) ^ l2 ≤ 2 ^ (l1 + l2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hW1 : W z - 1 = l1 + l2 + 1 := by simp only [W]; omega
  rw [Fits, hW1, pow_succ, abs_lt]
  have a1' : (Nat.fromBitsLE (pairFst (pairFst (primeOut g (Y z) (P z)).tail)) : ℤ) < 2 ^ l1 := by
    exact_mod_cast a1
  have b1' : (Nat.fromBitsLE (pairSnd (pairFst (primeOut g (Y z) (P z)).tail)) : ℤ) < 2 ^ l1 := by
    exact_mod_cast b1
  have a2' : (Nat.fromBitsLE (pairFst (pairFst (primeOut g (Y z) (Q z)).tail)) : ℤ) < 2 ^ l2 := by
    exact_mod_cast a2
  have b2' : (Nat.fromBitsLE (pairSnd (pairFst (primeOut g (Y z) (Q z)).tail)) : ℤ) < 2 ^ l2 := by
    exact_mod_cast b2
  constructor <;> linarith [Int.natCast_nonneg (Nat.fromBitsLE (pairFst (pairFst
    (primeOut g (Y z) (P z)).tail))), Int.natCast_nonneg (Nat.fromBitsLE (pairSnd (pairFst
    (primeOut g (Y z) (P z)).tail))), Int.natCast_nonneg (Nat.fromBitsLE (pairFst (pairFst
    (primeOut g (Y z) (Q z)).tail))), Int.natCast_nonneg (Nat.fromBitsLE (pairSnd (pairFst
    (primeOut g (Y z) (Q z)).tail)))]

/-- Equality of the orders `δ` at two primes is a polynomial-time predicate. -/
theorem ordEq_fpPred (hg : g ∈ FP) (hY : Y ∈ FP) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    FPPred fun z => primeOrd (primeOut g (Y z) (P z)) = primeOrd (primeOut g (Y z) (Q z)) :=
  ((ordLe_fpPred hg hY hP hQ).and (ordLe_fpPred hg hY hQ hP)).of_iff fun _ =>
    le_antisymm_iff.symm

/-- The bit bound for `2B₀` is polynomial in the number of positions. -/
theorem bitBound_unary (hN : UnaryFn N) : UnaryFn fun z => bitBound (N z) :=
  ((UnaryFn.const 4).mul ((hN.add (UnaryFn.const 1)).pow_const 2)).add (UnaryFn.const 2)

/-- The bound on the primes used by the acceptance rule is polynomial in the number of positions. -/
theorem primeCap_unary (hN : UnaryFn N) : UnaryFn fun z => primeCap (N z) :=
  ((UnaryFn.const 8).mul (((bitBound_unary hN).add (UnaryFn.const 1)).pow_const 2)).add
    (UnaryFn.const 1)

/-- `2B₀` as a word. -/
theorem coeffBound_wordFn {W : List Bool → ℕ} (hW : UnaryFn W) (hN : UnaryFn N) :
    WordFn W fun z => 2 * (coeffBound (N z) : ℤ) := by
  have h := (WordFn.const hW 2).mul ((WordFn.factorial hW (hN.add (UnaryFn.const 1))).mul
    (((WordFn.const hW 2).pow hN).pow (hN.add (UnaryFn.const 1))))
  exact h.of_eq fun z => by simp [coeffBound]

/-- The coefficient bound `B₀` `s! M₀^s` is positive. -/
theorem one_le_coeffBound (N : ℕ) : 1 ≤ coeffBound N :=
  Nat.mul_pos (Nat.factorial_pos _) (by positivity)

/-- `2B₀` `s! M₀^s` fits in `bitBound N` bits. -/
theorem two_mul_coeffBound_lt (N : ℕ) : 2 * coeffBound N < 2 ^ bitBound N := by
  have h := two_mul_sq_lt N
  have h1 := one_le_coeffBound N
  have : coeffBound N ≤ coeffBound N ^ 2 := by nlinarith
  omega

/-- The product of the selected primes is at most `c^c < 2^{c²+1}` for `c = primeCap N`. -/
theorem prod_select_le (c : ℕ) (S : ℕ → Prop) [DecidablePred S] :
    0 ≤ ∏ p ∈ range c, (if S p then (p : ℤ) else 1) ∧
      ∏ p ∈ range c, (if S p then (p : ℤ) else 1) < 2 ^ (c * c + 1) := by
  have hle : ∀ p ∈ range c, (0 : ℤ) ≤ (if S p then (p : ℤ) else 1) ∧
      (if S p then (p : ℤ) else 1) ≤ c := fun p hp => by
    have := mem_range.1 hp
    split_ifs <;> constructor <;> omega
  refine ⟨prod_nonneg fun p hp => (hle p hp).1, ?_⟩
  calc ∏ p ∈ range c, (if S p then (p : ℤ) else 1) ≤ ∏ _p ∈ range c, (c : ℤ) :=
        prod_le_prod₀ (fun p hp => (hle p hp).1) fun p hp => (hle p hp).2
    _ = (c : ℤ) ^ c := by rw [prod_const, card_range]
    _ ≤ ((2 : ℤ) ^ c) ^ c := pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (Nat.lt_two_pow_self).le) _
    _ < 2 ^ (c * c + 1) := by
      rw [← pow_mul, pow_succ]; linarith [pow_pos (two_pos (α := ℤ)) (c * c)]

end Counting
