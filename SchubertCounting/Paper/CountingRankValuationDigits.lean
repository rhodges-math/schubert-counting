module

public import SchubertCounting.Paper.CountingRecoverDigits
public import Mathlib.Order.PiLex

/-!
# Reading bounded integral valuation rows

Place the first coordinate at the largest power of the base. A common shift
converts the bounded signed coordinates into ordinary nonnegative digits.
-/

@[expose] public section

namespace Counting.RankExample.ValuationDigits

open Finset
open scoped BigOperators

variable {d : ℕ}

/-- The radix power of a coordinate, with larger powers earlier in lexicographic order. -/
def valuationPlace (i : Fin d) : ℕ := d - 1 - i.val

/-- The signed reading of a row in base 8192. -/
def readValuation (x : Fin d → ℤ) : ℤ :=
  ∑ i, x i * (8192 : ℤ) ^ valuationPlace i

/-- The range of signed digits for base 8192. -/
def ValuationBound (x : Fin d → ℤ) : Prop :=
  ∀ i, -(4096 : ℤ) ≤ x i ∧ x i < 4096

private theorem valuationPlace_injective : Function.Injective (@valuationPlace d) := by
  intro i j e
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold valuationPlace at e
  omega

private def shiftedDigit (x : Fin d → ℤ) (i : Fin d) : ℕ := (x i + 4096).toNat

private theorem shiftedDigit_lt {x : Fin d → ℤ} (h : ValuationBound x) (i : Fin d) :
    shiftedDigit x i < 8192 := by
  obtain ⟨hl, hu⟩ := h i
  unfold shiftedDigit
  omega

private theorem shiftedDigit_cast {x : Fin d → ℤ} (h : ValuationBound x) (i : Fin d) :
    (shiftedDigit x i : ℤ) = x i + 4096 := by
  have hl := (h i).1
  exact Int.toNat_of_nonneg (by omega)

private theorem readValuation_shift {x : Fin d → ℤ} (h : ValuationBound x) :
    (Counting.digitSum 8192 valuationPlace (shiftedDigit x) : ℤ) =
      readValuation x + ∑ i : Fin d, (4096 : ℤ) * 8192 ^ valuationPlace i := by
  rw [Counting.digitSum, Nat.cast_sum, readValuation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, shiftedDigit_cast h, add_mul]

/-- If two bounded rows first differ at one coordinate, the readings decide by that coordinate. -/
theorem readValuation_lt_at {x y : Fin d → ℤ} (hx : ValuationBound x) (hy : ValuationBound y)
    {i : Fin d} (hEq : ∀ j < i, x j = y j) (hLt : x i < y i) :
    readValuation x < readValuation y := by
  have hLt' : shiftedDigit x i < shiftedDigit y i := by
    have h1 := shiftedDigit_cast hx i
    have h2 := shiftedDigit_cast hy i
    omega
  have hEq' (j : Fin d) (hj : valuationPlace i < valuationPlace j) :
      shiftedDigit x j = shiftedDigit y j := by
    have hji : j < i := by
      have hi := i.isLt
      have hJ := j.isLt
      unfold valuationPlace at hj
      omega
    simp only [shiftedDigit, hEq j hji]
  have ht := Counting.digitSum_lt_of_first valuationPlace_injective (by decide)
    (shiftedDigit_lt hx) hLt' hEq'
  have hInt : (Counting.digitSum 8192 valuationPlace (shiftedDigit x) : ℤ) <
      (Counting.digitSum 8192 valuationPlace (shiftedDigit y) : ℤ) := by exact_mod_cast ht
  rw [readValuation_shift hx, readValuation_shift hy] at hInt
  omega

/-- The integer reading preserves the lexicographic order on bounded rows in both directions. -/
theorem readValuation_lt_iff {x y : Fin d → ℤ} (hx : ValuationBound x) (hy : ValuationBound y) :
    readValuation x < readValuation y ↔ toLex x < toLex y := by
  constructor
  · intro h
    by_contra hbad
    rcases lt_or_eq_of_le (le_of_not_gt hbad) with hlt | he
    · obtain ⟨i, hEq, hLt⟩ := hlt
      exact (readValuation_lt_at hy hx hEq hLt).not_ge h.le
    · have he' : y = x := congrArg ofLex he
      rw [he'] at h
      exact (lt_irrefl _) h
  · rintro ⟨i, hEq, hLt⟩
    exact readValuation_lt_at hx hy hEq hLt

/-- Equal readings of bounded rows give equal valuation vectors. -/
theorem eq_of_readValuation_eq {x y : Fin d → ℤ} (hx : ValuationBound x) (hy : ValuationBound y)
    (h : readValuation x = readValuation y) : x = y := by
  rcases lt_trichotomy (toLex x) (toLex y) with hlt | he | hgt
  · exact False.elim (((readValuation_lt_iff hx hy).mpr hlt).ne h)
  · exact congrArg ofLex he
  · exact False.elim (((readValuation_lt_iff hy hx).mpr hgt).ne h.symm)

/-- Reading the zero row gives zero. -/
@[simp] theorem readValuation_zero : readValuation (fun _ : Fin d => 0) = 0 := by
  simp [readValuation]

/-- Reading distributes over addition of rows. -/
theorem readValuation_add (x y : Fin d → ℤ) :
    readValuation (fun i => x i + y i) = readValuation x + readValuation y := by
  simp only [readValuation, add_mul, Finset.sum_add_distrib]

/-- Reading distributes over subtraction of rows. -/
theorem readValuation_sub (x y : Fin d → ℤ) :
    readValuation (fun i => x i - y i) = readValuation x - readValuation y := by
  simp only [readValuation, sub_mul, Finset.sum_sub_distrib]

/-- Reading distributes over multiplication by an integer. -/
theorem readValuation_mul (k : ℤ) (x : Fin d → ℤ) :
    readValuation (fun i => k * x i) = k * readValuation x := by
  simp only [readValuation, Finset.mul_sum, mul_assoc]

/-- Reading commutes with the pointwise sum of a list of rows. -/
theorem readValuation_listSum (rows : List (Fin d → ℤ)) :
    readValuation (fun i => (rows.map (· i)).sum) = (rows.map readValuation).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, readValuation_add, ih]

end Counting.RankExample.ValuationDigits
