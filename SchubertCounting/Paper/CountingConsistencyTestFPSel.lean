module

public import SchubertCounting.Paper.CountingConsistencyTestFPCutoff

/-!
# The acceptance rule over several primes is a polynomial-time test

`selRule_fpPred`: for a test `g ∈ FP` at one prime and a number of positions `N` in unary, the
rule `SelRule g y (N y)` is decided in polynomial time. The consecutive-prime cutoff is
computed in unary, the orders are compared as binary numbers, and the selected-prime product
and `2B₀` are compared as words of polynomial width.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming Finset

variable {g : List Bool → List Bool} {N : List Bool → ℕ}

/-- The comparison with the selected primes at a prime `q` (context `pair y 1^q`). -/
theorem selProd_fpPred (hg : g ∈ FP) (hN : UnaryFn N) :
    FPPred fun w => 2 * (coeffBound (N (pairFst w)) : ℤ) <
      ∏ p ∈ range (primeCutoff (N (pairFst w))),
        (if p.Prime ∧ primeKept (primeOut g (pairFst w) p) ∧
          primeOrd (primeOut g (pairFst w) p) =
            primeOrd (primeOut g (pairFst w) (pairSnd w).length) then (p : ℤ) else 1) := by
  have hN1 : UnaryFn fun w => N (pairFst w) := hN.lift
  have hc1 := primeCutoff_unary hN1
  set W : List Bool → ℕ := fun w =>
    primeCutoff (N (pairFst w)) * primeCutoff (N (pairFst w)) + bitBound (N (pairFst w)) + 3
  have hW : UnaryFn W := ((hc1.mul hc1).add (bitBound_unary hN1)).add (UnaryFn.const 3)
  have hY2 : (fun w2 => pairFst (pairFst w2)) ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hcond : FPPred fun w2 => (pairSnd w2).length.Prime ∧
      primeKept (primeOut g (pairFst (pairFst w2)) (pairSnd w2).length) ∧
      primeOrd (primeOut g (pairFst (pairFst w2)) (pairSnd w2).length) =
        primeOrd (primeOut g (pairFst (pairFst w2)) (pairSnd (pairFst w2)).length) :=
    (prime_fpPred UnaryFn.index).and ((primeKept_fpPred hg hY2 UnaryFn.index).and
      (ordEq_fpPred hg hY2 UnaryFn.index UnaryFn.index.lift))
  have hf := WordFn.ite hcond (WordFn.ofNat hW.lift UnaryFn.index) (WordFn.const hW.lift 1)
  have hprod := WordFn.prod (n := fun w => primeCutoff (N (pairFst w)))
    (f := fun w p => if p.Prime ∧ primeKept (primeOut g (pairFst w) p) ∧
      primeOrd (primeOut g (pairFst w) p) =
        primeOrd (primeOut g (pairFst w) (pairSnd w).length) then (p : ℤ) else 1) hW hc1 hf
  refine FPPred.lt_of_wordFn (coeffBound_wordFn hW hN1) hprod fun w => ?_
  obtain ⟨h0, h1⟩ := prod_select_le (primeCutoff (N (pairFst w))) fun p => p.Prime ∧
    primeKept (primeOut g (pairFst w) p) ∧ primeOrd (primeOut g (pairFst w) p) =
      primeOrd (primeOut g (pairFst w) (pairSnd w).length)
  have h2 : (2 * coeffBound (N (pairFst w)) : ℤ) < 2 ^ bitBound (N (pairFst w)) := by
    exact_mod_cast two_mul_coeffBound_lt _
  set c := primeCutoff (N (pairFst w))
  set b := bitBound (N (pairFst w))
  have hWw : W w - 1 = c * c + b + 2 := by simp only [W, c, b]; omega
  have e1 : (2 : ℤ) ^ (c * c + 1) ≤ 2 ^ (c * c + b + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have e2 : (2 : ℤ) ^ b ≤ 2 ^ (c * c + b + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Fits, hWw, abs_lt]
  constructor <;> linarith [Int.natCast_nonneg (coeffBound (N (pairFst w)))]

/-- **The acceptance rule is a polynomial-time test.** -/
theorem selRule_fpPred (hg : g ∈ FP) (hN : UnaryFn N) : FPPred fun y => SelRule g y (N y) := by
  have hN1 : UnaryFn fun w => N (pairFst w) := hN.lift
  have hY2 : (fun w2 => pairFst (pairFst w2)) ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hY3 : (fun w3 => pairFst (pairFst (pairFst w3))) ∈ FP :=
    mem_FP_comp (f := pairFst) (g := fun w => pairFst (pairFst w)) pairFst_mem_FP hY2
  -- the minimality of the order at `q`
  have hR : FPPred fun w2 => (pairSnd w2).length.Prime →
      primeKept (primeOut g (pairFst (pairFst w2)) (pairSnd w2).length) →
      primeOrd (primeOut g (pairFst (pairFst w2)) (pairSnd (pairFst w2)).length) ≤
      primeOrd (primeOut g (pairFst (pairFst w2)) (pairSnd w2).length) :=
    ((prime_fpPred UnaryFn.index).not.or ((primeKept_fpPred hg hY2 UnaryFn.index).not.or
      (ordLe_fpPred hg hY2 UnaryFn.index.lift UnaryFn.index))).of_iff fun _ => by
        simp only [imp_iff_not_or]
  have hmin : FPPred fun w => ∀ p < primeCutoff (N (pairFst w)),
      (pairSnd (pair w (List.replicate p true))).length.Prime →
      primeKept (primeOut g (pairFst (pairFst (pair w (List.replicate p true))))
        (pairSnd (pair w (List.replicate p true))).length) →
      primeOrd (primeOut g (pairFst (pairFst (pair w (List.replicate p true))))
        (pairSnd (pairFst (pair w (List.replicate p true)))).length) ≤
      primeOrd (primeOut g (pairFst (pairFst (pair w (List.replicate p true))))
        (pairSnd (pair w (List.replicate p true))).length) :=
    FPPred.forall_lt (primeCutoff_unary hN1) hR
  -- the covering of the positions
  have hcov : FPPred fun w => ∀ t < N (pairFst w), ∃ p < primeCutoff (N (pairFst (pairFst
      (pair w (List.replicate t true))))),
      (pairSnd (pair (pair w (List.replicate t true)) (List.replicate p true))).length.Prime ∧
      primeKept (primeOut g (pairFst (pairFst (pairFst
        (pair (pair w (List.replicate t true)) (List.replicate p true)))))
        (pairSnd (pair (pair w (List.replicate t true)) (List.replicate p true))).length) ∧
      primeOrd (primeOut g (pairFst (pairFst (pairFst
        (pair (pair w (List.replicate t true)) (List.replicate p true)))))
        (pairSnd (pair (pair w (List.replicate t true)) (List.replicate p true))).length) =
      primeOrd (primeOut g (pairFst (pairFst (pairFst
        (pair (pair w (List.replicate t true)) (List.replicate p true)))))
        (pairSnd (pairFst (pairFst
          (pair (pair w (List.replicate t true)) (List.replicate p true))))).length) ∧
      primeNz (primeOut g (pairFst (pairFst (pairFst
        (pair (pair w (List.replicate t true)) (List.replicate p true)))))
        (pairSnd (pair (pair w (List.replicate t true)) (List.replicate p true))).length)
        (pairSnd (pairFst (pair (pair w (List.replicate t true))
          (List.replicate p true)))).length :=
    FPPred.forall_lt hN1 (FPPred.exists_lt (primeCutoff_unary hN1.lift)
      ((prime_fpPred UnaryFn.index).and ((primeKept_fpPred hg hY3 UnaryFn.index).and
        ((ordEq_fpPred hg hY3 UnaryFn.index UnaryFn.index.lift.lift).and
          (primeNz_fpPred hg hY3 UnaryFn.index UnaryFn.index.lift)))))
  have hin := (prime_fpPred UnaryFn.index).and
    ((primeKept_fpPred hg pairFst_mem_FP UnaryFn.index).and
      (hmin.and ((selProd_fpPred hg hN).and hcov)))
  refine (FPPred.exists_lt (primeCutoff_unary hN) hin).of_iff fun y => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, SelRule]

end Counting
