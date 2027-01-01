module

public import SchubertCounting.Paper.CountingConsistencyTestFPRule

/-!
# Computing the consecutive-prime cutoff in polynomial time (§6)

For each candidate bound, multiply the primes below it by trial division. The product and the
threshold fit in words of polynomial width. A bounded search returns the first crossing in unary.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming Finset

private theorem cast_primeProduct (c : ℕ) :
    (primeProduct c : ℤ) = ∏ p ∈ range c, if p.Prime then (p : ℤ) else 1 := by
  rw [primeProduct, Nat.cast_prod, primesBelow, Finset.prod_filter]

/-- The prime product at a unary bound can be computed modulo any polynomial word width. -/
theorem primeProduct_wordFn {W C : List Bool → ℕ} (hW : UnaryFn W) (hC : UnaryFn C) :
    WordFn W fun w => (primeProduct (C w) : ℤ) := by
  have h := WordFn.ite (prime_fpPred UnaryFn.index) (WordFn.ofNat hW.lift UnaryFn.index)
    (WordFn.const hW.lift 1)
  exact (WordFn.prod (f := fun _ p => if p.Prime then (p : ℤ) else 1) hW hC h).of_eq fun w =>
    (cast_primeProduct (C w)).symm

/-- Bounded search for the first threshold crossing is polynomial time in unary. -/
theorem primePrefix_unary {T C K : List Bool → ℕ} (hC : UnaryFn C) (hK : UnaryFn K)
    (hT : ∀ {W : List Bool → ℕ}, UnaryFn W → WordFn W fun w => (T w : ℤ))
    (hbound : ∀ w, T w < 2 ^ K w) : UnaryFn fun w => primePrefix (T w) (C w) := by
  let W : List Bool → ℕ := fun w => C w * C w + K w + 3
  have hW : UnaryFn W := ((hC.mul hC).add hK).add (UnaryFn.const 3)
  let J : List Bool → ℕ := fun w => min (pairSnd w).length (C (pairFst w))
  have hJ : UnaryFn J := UnaryFn.index.min hC.lift
  have hfit : ∀ w, Fits (W (pairFst w)) ((T (pairFst w) : ℤ) - primeProduct (J w)) := by
    intro w
    set c := C (pairFst w)
    set k := K (pairFst w)
    have hj : J w ≤ c := min_le_right _ _
    have hprod := prod_select_le (J w) Nat.Prime
    rw [← cast_primeProduct] at hprod
    have ht : (T (pairFst w) : ℤ) < 2 ^ k := by exact_mod_cast hbound (pairFst w)
    have hpow : (2 : ℤ) ^ (J w * J w + 1) ≤ 2 ^ (c * c + k + 2) := by
      have hmul := Nat.mul_le_mul hj hj
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow' : (2 : ℤ) ^ k ≤ 2 ^ (c * c + k + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hw : W (pairFst w) - 1 = c * c + k + 2 := by simp only [W, c, k]; omega
    rw [Fits, hw, abs_lt]
    constructor <;> linarith [hprod.1, hprod.2, Int.natCast_nonneg (T (pairFst w))]
  have hp : FPPred fun w => T (pairFst w) < primeProduct (J w) :=
    (FPPred.lt_of_wordFn ((hT hW).comp pairFst_mem_FP) (primeProduct_wordFn hW.lift hJ)
      hfit).of_iff fun _ => by exact_mod_cast Iff.rfl
  refine UnaryFn.firstIdx_of_iff hC hp fun w j hj => ?_
  simp only [J, pairSnd_pair, pairFst_pair, List.length_replicate, min_eq_left hj.le]

/-- The §6 cutoff is computed in unary, including the first prime that makes the product exceed
`2B₀²`. -/
theorem primeCutoff_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun w => primeCutoff (N w) := by
  apply primePrefix_unary (T := fun w => 2 * coeffBound (N w) ^ 2)
    (primeCap_unary hN) (bitBound_unary hN) ?_ (fun w => two_mul_sq_lt (N w))
  intro W hW
  have hB := (WordFn.factorial hW (hN.add (UnaryFn.const 1))).mul
    (((WordFn.const hW 2).pow hN).pow (hN.add (UnaryFn.const 1)))
  have hB' : WordFn W fun w => (coeffBound (N w) : ℤ) :=
    hB.of_eq fun w => by simp [coeffBound]
  exact ((coeffBound_wordFn hW hN).mul hB').of_eq fun w => by push_cast; ring

end Counting
