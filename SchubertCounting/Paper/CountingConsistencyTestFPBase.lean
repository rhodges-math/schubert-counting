module

public import SchubertCounting.Paper.CountingConsistencyTestRule
public import SchubertCounting.Paper.CountingMembershipFPCheck

/-!
# Polynomial-time pieces of the test of Theorem 6.16

* `headD_fpPred`, `getD_fpPred`: reading one bit of a computed string;
* `prime_fpPred`: trial division for a number given in unary (the prime values are polynomially
  bounded, so trial division suffices);
* `fromBits_wordFn`: a computed binary number is a word at any larger polynomial width;
* `primeOut_mem_FP`, `primeKept_fpPred`, `primeNz_fpPred`, `ordPos_wordFn`, `ordNeg_wordFn`: the
  output of the test at one prime and its fields.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming

variable {X : List Bool → List Bool} {T F : List Bool → ℕ}

/-- The first bit of a word computed in FP is a polynomial-time predicate. -/
theorem headD_fpPred (hX : X ∈ FP) : FPPred fun z => (X z).headD false = true := by
  have h : (fun z => (X z ++ [false]).take 1) ∈ FP :=
    take_mem_FP (Cobham.appendFn_mem_FP hX (constFn_mem_FP [false])) (UnaryFn.const 1)
  refine (FPPred.of_flag (v := fun z => (X z).headD false) (mem_FP_of_eq h fun z => ?_))
  cases X z <;> rfl

/-- Reading the bit at `t` as the first bit after dropping `t` bits. -/
theorem getD_eq_headD_drop : ∀ (l : List Bool) (t : ℕ), l.getD t false = (l.drop t).headD false
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | _ :: l, t + 1 => by rw [List.getD_cons_succ, List.drop_succ_cons, getD_eq_headD_drop l t]

/-- The bit at a unary position of a word computed in FP is a polynomial-time predicate. -/
theorem getD_fpPred (hX : X ∈ FP) (hT : UnaryFn T) :
    FPPred fun z => (X z).getD (T z) false = true :=
  (headD_fpPred (drop_mem_FP hX hT)).of_iff fun z => by rw [getD_eq_headD_drop]

/-- **Trial division** for a number in unary. -/
theorem prime_fpPred (hF : UnaryFn F) : FPPred fun z => (F z).Prime := by
  have hd : FPPred fun w => (pairSnd w).length ∣ F (pairFst w) → (pairSnd w).length = 1 :=
    ((FPPred.eq ((hF.lift).mod UnaryFn.index) (UnaryFn.const 0)).not.or
      (FPPred.eq UnaryFn.index (UnaryFn.const 1))).of_iff fun w => by
        rw [Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]
  refine ((FPPred.le (UnaryFn.const 2) hF).and (FPPred.forall_lt hF hd)).of_iff fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  exact Nat.prime_def_lt.symm

/-- A computed binary number as a word of larger width. -/
theorem fromBits_wordFn {W : List Bool → ℕ} (hW : UnaryFn W) (hX : X ∈ FP)
    (hle : ∀ z, (X z).length ≤ W z) : WordFn W fun z => (Nat.fromBitsLE (X z) : ℤ) := by
  refine mem_FP_of_eq (fitTo_mem_FP hW hX) fun z => ?_
  rw [fitTo_unsigned_word _ _ (hle z), Complexity.binValLE_eq_fromBitsLE]

/-- A number read from `l` bits is below `2 ^ l.length`. -/
theorem fromBitsLE_lt (l : List Bool) : Nat.fromBitsLE l < 2 ^ l.length := by
  rw [← Complexity.binValLE_eq_fromBitsLE]; exact binValLE_lt l

variable {g : List Bool → List Bool} {Y : List Bool → List Bool} {P : List Bool → ℕ}

/-- The output of the test at one prime at a unary prime is in FP. -/
theorem primeOut_mem_FP (hg : g ∈ FP) (hY : Y ∈ FP) (hP : UnaryFn P) :
    (fun z => primeOut g (Y z) (P z)) ∈ FP :=
  mem_FP_comp (mem_FP_pair hY (hP.replicate_mem_FP true)) hg

/-- Dropping the first bit is in FP. -/
theorem tail_mem_FP (hX : X ∈ FP) : (fun z => (X z).tail) ∈ FP :=
  mem_FP_of_eq (drop_mem_FP hX (UnaryFn.const 1)) fun _ => List.drop_one

/-- Whether a prime is retained is a polynomial-time predicate. -/
theorem primeKept_fpPred (hg : g ∈ FP) (hY : Y ∈ FP) (hP : UnaryFn P) :
    FPPred fun z => primeKept (primeOut g (Y z) (P z)) :=
  headD_fpPred (primeOut_mem_FP hg hY hP)

/-- Whether the coefficient at a position is nonzero is polynomial-time. -/
theorem primeNz_fpPred (hg : g ∈ FP) (hY : Y ∈ FP) (hP : UnaryFn P) (hT : UnaryFn T) :
    FPPred fun z => primeNz (primeOut g (Y z) (P z)) (T z) :=
  getD_fpPred (mem_FP_comp (tail_mem_FP (primeOut_mem_FP hg hY hP)) pairSnd_mem_FP) hT

/-- The positive part of the order, at a width at least the output length. -/
theorem ordPos_wordFn {W : List Bool → ℕ} (hW : UnaryFn W) (hg : g ∈ FP) (hY : Y ∈ FP)
    (hP : UnaryFn P) (hle : ∀ z, (primeOut g (Y z) (P z)).length ≤ W z) :
    WordFn W fun z => (Nat.fromBitsLE (pairFst (pairFst (primeOut g (Y z) (P z)).tail)) : ℤ) :=
  fromBits_wordFn hW (mem_FP_comp (mem_FP_comp (tail_mem_FP (primeOut_mem_FP hg hY hP))
    pairFst_mem_FP) pairFst_mem_FP) fun z =>
    ((pairFst_length_le _).trans ((pairFst_length_le _).trans
      (by rw [List.length_tail]; omega))).trans (hle z)

/-- The negative part of the order. -/
theorem ordNeg_wordFn {W : List Bool → ℕ} (hW : UnaryFn W) (hg : g ∈ FP) (hY : Y ∈ FP)
    (hP : UnaryFn P) (hle : ∀ z, (primeOut g (Y z) (P z)).length ≤ W z) :
    WordFn W fun z => (Nat.fromBitsLE (pairSnd (pairFst (primeOut g (Y z) (P z)).tail)) : ℤ) :=
  fromBits_wordFn hW (mem_FP_comp (mem_FP_comp (tail_mem_FP (primeOut_mem_FP hg hY hP))
    pairFst_mem_FP) pairSnd_mem_FP) fun z =>
    ((pairSnd_length_le _).trans ((pairFst_length_le _).trans
      (by rw [List.length_tail]; omega))).trans (hle z)

end Counting
