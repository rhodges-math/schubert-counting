import Mathlib.Data.Nat.Log
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity

/-! # Numerical parameters for the fixed substitution -/

namespace Counting

/-- Difference between output and input lengths. -/
def foldedGap (s l : ℕ) : ℕ := 2 * l * l * s

/-- Exponent of the least power of two above the size bound times the gap. -/
def foldedCycleExponent (s l : ℕ) : ℕ := Nat.clog 2 (s * foldedGap s l + 1)

/-- The cycle length and output length. -/
def foldedCycle (s l : ℕ) : ℕ := 2 ^ foldedCycleExponent s l

/-- Number of prescribed input values in each rectangular evaluation. -/
def foldedInputCount (s l : ℕ) : ℕ := foldedCycle s l - foldedGap s l

/-- The largest stretch endpoint, excluded from the list of used powers. -/
def foldedStretchLimit (s l : ℕ) : ℕ := foldedInputCount s l + (l + 1) * foldedCycle s l

/-- Exponent of the least power of two above the size of the square test. -/
def foldedOrbitExponent (s l : ℕ) : ℕ := Nat.clog 2 (s * foldedCycle s l + 1)

/-- The degree of the wrap field and the number of wrap conjugates over the working field. -/
def foldedOrbitCount (s l : ℕ) : ℕ := 2 ^ foldedOrbitExponent s l

/-- Degree of the shortest quadratic tower with enough nonzero stretch candidates. -/
def foldedWorkingDegree (q s l : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (Nat.clog q ((foldedStretchLimit s l) ^ 2 + 2))

private theorem folded_nextPow_bound {x : ℕ} (hx : 0 < x) :
    2 ^ Nat.clog 2 (x + 1) ≤ 2 * x := by
  have h1 : 1 < x + 1 := Nat.succ_lt_succ hx
  have he := Nat.clog_pos (by decide : 1 < 2) h1
  have hd := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h1
  have hs : (Nat.clog 2 (x + 1)).pred.succ = Nat.clog 2 (x + 1) := Nat.succ_pred_eq_of_pos he
  have hm : 2 ^ Nat.clog 2 (x + 1) = 2 ^ (Nat.clog 2 (x + 1)).pred * 2 := by
    rw [← Nat.pow_succ, hs]
  omega

/-- The chosen cycle length exceeds the product of the size bound and the gap. -/
theorem foldedCycle_large (s l : ℕ) : s * foldedGap s l < foldedCycle s l :=
  (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)

/-- The cycle length has the required gap above the input length. -/
theorem foldedCycle_gap {s l : ℕ} (hs : 0 < s) :
    foldedCycle s l = foldedInputCount s l + foldedGap s l := by
  have hle : foldedGap s l ≤ s * foldedGap s l := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (foldedGap s l) hs
  exact (Nat.sub_add_cancel (hle.trans (foldedCycle_large s l).le)).symm

/-- The output length is at most twice the threshold for the power-of-two choice. -/
theorem foldedCycle_le {s l : ℕ} (hs : 0 < s) (hl : 0 < l) :
    foldedCycle s l ≤ 2 * (s * foldedGap s l) := by
  apply folded_nextPow_bound
  unfold foldedGap
  positivity

/-- The cycle exponent is positive when there is a letter and a nonzero size bound. -/
theorem foldedCycleExponent_pos {s l : ℕ} (hs : 0 < s) (hl : 0 < l) :
    0 < foldedCycleExponent s l := by
  apply Nat.clog_pos (by decide : 1 < 2)
  have hp : 0 < s * foldedGap s l := by unfold foldedGap; positivity
  exact Nat.succ_lt_succ hp

/-- The orbit degree is larger than the largest square which is tested. -/
theorem foldedOrbit_large (s l : ℕ) : s * foldedCycle s l < foldedOrbitCount s l :=
  (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)

/-- The chosen orbit degree is at most twice the largest square size. -/
theorem foldedOrbit_le {s l : ℕ} (hs : 0 < s) :
    foldedOrbitCount s l ≤ 2 * (s * foldedCycle s l) := by
  apply folded_nextPow_bound
  unfold foldedCycle
  positivity

/-- The penultimate wrap field may be taken to contain the conjugation field. -/
theorem foldedOrbitExponent_lt {s l : ℕ} (hs : 0 < s) :
    foldedCycleExponent s l < foldedOrbitExponent s l := by
  by_contra! he
  have hle : foldedOrbitCount s l ≤ foldedCycle s l := Nat.pow_le_pow_right (by decide) he
  have hle' : foldedCycle s l ≤ s * foldedCycle s l := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (foldedCycle s l) hs
  exact (foldedOrbit_large s l).not_ge (hle.trans hle')

/-- The cardinality of the working field has room for the required distinct nonzero trials. -/
theorem foldedWorkingDegree_large {q : ℕ} (hq : 1 < q) (s l : ℕ) :
    (foldedStretchLimit s l) ^ 2 + 2 ≤ q ^ foldedWorkingDegree q s l :=
  (Nat.le_pow_clog hq _).trans
    (Nat.pow_le_pow_right hq.le (Nat.le_pow_clog (by decide) _))

end Counting
