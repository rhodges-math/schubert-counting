module

public import SchubertCounting.FPFields.FactorStr
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Degrees along the prime factor tower

Trial division determines the next prime factor. The remaining quotient decreases while
it is greater than one, and the complementary factor of the specified degree gives the
dimension reached along the field tower.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

private theorem minFac_firstIdx {n : ℕ} (hn : 1 < n) :
    firstIdx (fun j => 2 ≤ j ∧ n % j = 0) (n + 1) = n.minFac := by
  apply firstIdx_eq_of ((Nat.minFac_le (by omega : 0 < n)).trans (Nat.le_succ n))
  · intro j hj h
    exact (Nat.minFac_le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero h.2)).not_gt hj
  · intro _
    exact ⟨(Nat.minFac_prime (by omega : n ≠ 1)).two_le,
      Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)⟩

/-- Trial division for the least prime factor is polynomial-time in the unary input. -/
theorem minFac_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun q => (N q).minFac := by
  have h := UnaryFn.firstIdx_of_iff (p := fun q j => 2 ≤ j ∧ N q % j = 0)
    (hN.add (UnaryFn.const 1)) ((FPPred.le (UnaryFn.const 2) UnaryFn.idx).and
      (FPPred.eq ((hN.comp pairFst_mem_FP).mod UnaryFn.idx) (UnaryFn.const 0)))
    fun q j _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  refine (UnaryFn.ite (FPPred.eq hN (UnaryFn.const 0)) (UnaryFn.const 2)
    (UnaryFn.ite (FPPred.eq hN (UnaryFn.const 1)) (UnaryFn.const 1) h)).of_eq fun q => ?_
  by_cases h0 : N q = 0
  · simp [h0]
  by_cases h1 : N q = 1
  · simp [h1]
  simp only [ite_eq_right h0, ite_eq_right h1]
  exact minFac_firstIdx (by omega)

/-- The remaining quotient of the requested degree after `i` trial divisions. -/
def towerRem (h i : ℕ) : ℕ := (fun k : ℕ => k / k.minFac)^[i] (max 1 h)

/-- The next prime factor, equal to one after all factors have been used. -/
def towerFactor (h i : ℕ) : ℕ := (towerRem h i).minFac

/-- The dimension over the prime field at step `i`. -/
def towerDeg (D h i : ℕ) : ℕ := (max 1 h / towerRem h i) * D

/-- One step divides out the selected factor. -/
theorem towerRem_succ (h i : ℕ) : towerRem h (i + 1) = towerRem h i / towerFactor h i := by
  unfold towerRem towerFactor
  rw [Function.iterate_succ_apply']
  rfl

/-- The remaining quotient is positive. -/
theorem towerRem_pos (h i : ℕ) : 0 < towerRem h i := by
  induction i with
  | zero => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  | succ i ih =>
      rw [towerRem_succ]
      exact Nat.div_pos (Nat.minFac_le ih) (Nat.minFac_pos _)

/-- The remaining quotient divides the requested degree. -/
theorem towerRem_dvd (h i : ℕ) : towerRem h i ∣ max 1 h := by
  induction i with
  | zero => exact dvd_rfl
  | succ i ih =>
      rw [towerRem_succ]
      exact (show towerRem h i / towerFactor h i ∣ towerRem h i from
        ⟨towerFactor h i, (Nat.div_mul_cancel (Nat.minFac_dvd _)).symm⟩).trans ih

/-- The current prime-field dimension is at least the initial dimension. -/
theorem le_towerDeg (D h i : ℕ) : D ≤ towerDeg D h i :=
  Nat.le_mul_of_pos_left D (Nat.div_pos
    (Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (towerRem_dvd h i))
    (towerRem_pos h i))

/-- The initial dimension is the base dimension. -/
theorem towerDeg_zero (D h : ℕ) : towerDeg D h 0 = D := by
  have hh : 0 < max 1 h := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 h)
  simp [towerDeg, towerRem, Nat.div_self hh]

/-- Each step multiplies the dimension by the selected prime factor. -/
theorem towerDeg_succ (D h i : ℕ) :
    towerDeg D h (i + 1) = towerFactor h i * towerDeg D h i := by
  let r := towerRem h i
  let q := towerRem h (i + 1)
  let l := towerFactor h i
  have hr : q * l = r := by
    change towerRem h (i + 1) * l = r
    rw [towerRem_succ]
    exact Nat.div_mul_cancel (Nat.minFac_dvd r)
  have hq : max 1 h / q = (max 1 h / r) * l := calc
    _ = ((max 1 h / r) * r) / q := congrArg (· / q) (Nat.div_mul_cancel (towerRem_dvd h i)).symm
    _ = (((max 1 h / r) * l) * q) / q := by rw [← hr]; ac_rfl
    _ = _ := Nat.mul_div_cancel _ (towerRem_pos h (i + 1))
  change (max 1 h / q) * D = l * ((max 1 h / r) * D)
  rw [hq]
  ac_rfl

/-- A selected factor different from one is prime. -/
theorem towerFactor_prime {h i : ℕ} (hl : towerFactor h i ≠ 1) :
    (towerFactor h i).Prime :=
  Nat.minFac_prime (fun hr => hl (by simp [towerFactor, hr]))

private theorem towerRem_le (h i : ℕ) : towerRem h i ≤ max 1 (max 1 h - i) := by
  induction i with
  | zero => exact le_max_right _ _
  | succ i ih =>
      rw [towerRem_succ]
      rcases eq_or_lt_of_le (show 1 ≤ towerRem h i from towerRem_pos h i) with he | he
      · simp [towerFactor, ← he]
      · have hp := (Nat.minFac_prime (n := towerRem h i) (by omega)).one_lt
        have hd := Nat.div_lt_self (towerRem_pos h i) hp
        change towerRem h i / towerFactor h i < _ at hd
        omega

/-- After as many trials as the requested degree every factor has been used. -/
theorem towerRem_end (h : ℕ) : towerRem h (max 1 h) = 1 := by
  have hle := towerRem_le h (max 1 h)
  have hp := towerRem_pos h (max 1 h)
  simp only [Nat.sub_self, Nat.max_zero] at hle
  omega

/-- The final dimension is the prescribed multiple of the base dimension. -/
theorem towerDeg_end (D h : ℕ) : towerDeg D h (max 1 h) = max 1 h * D := by
  rw [towerDeg, towerRem_end, Nat.div_one]

/-- The remaining factor at an index is polynomial-time. -/
theorem towerRem_unary {H I : List Bool → ℕ} (hH : UnaryFn H) (hI : UnaryFn I) :
    UnaryFn fun q => towerRem (H q) (I q) :=
  let hB := (UnaryFn.const 1).max hH
  UnaryFn.iterate (s := fun _ k => k / k.minFac)
    (UnaryFn.idx.div (minFac_unary UnaryFn.idx)) hB hI hB fun q j _ =>
      Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (towerRem_dvd (H q) j)

/-- The current factor at an index is polynomial-time. -/
theorem towerFactor_unary {H I : List Bool → ℕ} (hH : UnaryFn H) (hI : UnaryFn I) :
    UnaryFn fun q => towerFactor (H q) (I q) :=
  minFac_unary (towerRem_unary hH hI)

/-- The current dimension at an index is polynomial-time. -/
theorem towerDeg_unary {D H I : List Bool → ℕ} (hD : UnaryFn D) (hH : UnaryFn H) (hI : UnaryFn I) :
    UnaryFn fun q => towerDeg (D q) (H q) (I q) :=
  (((UnaryFn.const 1).max hH).div (towerRem_unary hH hI)).mul hD

end FPFields
