module

public import SchubertCounting.FPFields.WorkingField

/-!
# Trial scalars in finite fields

The base-`p` digits of a trial index are its coordinates in the working field. This lists
distinct scalars as long as the indices are less than the field cardinality.
-/

@[expose] public section

namespace FPFields

open Complexity Finset FPLinearAlgebra LinearProgramming

/-- The base-`p` digits of an index as a field element code. -/
def trialS (p D i : ℕ) : List Bool :=
  (List.range D).flatMap fun j => ucode p (i / p ^ j % p)

/-- Indexing the trial scalars is polynomial-time in the unary index. -/
theorem trialS_FP {P D I : List Bool → ℕ} (hP : UnaryFn P) (hD : UnaryFn D) (hI : UnaryFn I) :
    (fun q => trialS (P q) (D q) (I q)) ∈ FP := by
  have hp := hP.comp pairFst_mem_FP
  have hi := hI.comp pairFst_mem_FP
  have hq : UnaryFn fun q => I (pairFst q) / P (pairFst q) ^ (pairSnd q).length :=
    (hi.div (hp.powMin UnaryFn.idx (hi.add (UnaryFn.const 1)))).of_eq fun q => by
      let i := I (pairFst q)
      let v := P (pairFst q) ^ (pairSnd q).length
      change i / min v (i + 1) = i / v
      rcases le_or_gt v (i + 1) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h.le, Nat.div_eq_of_lt (Nat.lt_succ_self i), Nat.div_eq_of_lt
          ((Nat.lt_succ_self i).trans h)]
  exact flatMap_range_mem_FP' hD (ucode_FP hp (hq.mod hp))

private theorem eq_of_trialDigits {p D i j : ℕ} (hi : i < p ^ D) (hj : j < p ^ D)
    (h : ∀ k < D, i / p ^ k % p = j / p ^ k % p) : i = j := by
  induction D generalizing i j with
  | zero =>
      rw [pow_zero] at hi hj
      omega
  | succ D ih =>
      have hi' : i / p < p ^ D := Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using hi)
      have hj' : j / p < p ^ D := Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using hj)
      have hmod : i % p = j % p := by
        simpa only [pow_zero, Nat.div_one] using h 0 (Nat.succ_pos D)
      have hdiv := ih hi' hj' fun k hk => by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact h (k + 1) (Nat.succ_lt_succ hk)
      calc
        i = i % p + p * (i / p) := (Nat.mod_add_div i p).symm
        _ = j % p + p * (j / p) := by rw [hmod, hdiv]
        _ = j := Nat.mod_add_div j p

section Basis

variable {p D : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
  (b : Module.Basis (Fin D) (ZMod p) K)

/-- The element with coordinates the digits of the trial index. -/
noncomputable def trialElt (i : ℕ) : K :=
  ∑ j ∈ range D, ((i / p ^ j % p : ℕ) : ZMod p) • bv b j

/-- Reading the coordinates of a trial scalar gives its digits. -/
theorem crd_trialElt (i : ℕ) {j : ℕ} (hj : j < D) :
    (crd b (trialElt b i) j).val = i / p ^ j % p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [trialElt, crd_sum_smul _ _ hj, ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.out.pos)]

/-- The digit code is the code of the corresponding trial scalar. -/
theorem trialS_enc (i : ℕ) : trialS p D i = eltEnc p b (trialElt b i) :=
  List.flatMap_congr fun j hj => by rw [crd_trialElt b i (List.mem_range.mp hj)]

/-- Trial scalars with indices below the field cardinality are distinct. -/
theorem trialElt_inj {i j : ℕ} (hi : i < p ^ D) (hj : j < p ^ D)
    (h : trialElt b i = trialElt b j) : i = j :=
  eq_of_trialDigits hi hj fun k hk => by rw [← crd_trialElt b i hk, ← crd_trialElt b j hk, h]

end Basis

variable (P N : List Bool → ℕ) (hP : UnaryFn P) (hN : UnaryFn N)
  [hF : ∀ z, Fact (P z).Prime]

/-- A trial scalar of the working field. -/
noncomputable def workTrial (z : List Bool) (i : ℕ) : (workField P N hP hN).K z :=
  trialElt (robBasis (workTable_valid P N hP hN z)) i

end FPFields
