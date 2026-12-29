import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Shortlex
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex

/-! # Power series in noncommuting variables

`SkewFields.NCSeries ι R` is the ring of formal power series in noncommuting variables `ξ_i`
(`i ∈ ι`) with coefficients in `R`: a series is a function on words (lists of letters), and the
coefficient of a product at a word `w` is `∑ f(u) g(v)` over the factorizations `w = u v`.

The words are ordered by degree first and then by dictionary order of the indices (type
`SkewFields.NCMonomial`); this is a well-order when the letters are well ordered, so the series
carry the lexicographic order of `Pi.Lex` (comparison at the first monomial where two series
differ), which is used for the Magnus order.
-/

namespace SkewFields

open Finset

/-- Formal power series in noncommuting variables indexed by `ι`: functions on words. -/
def NCSeries (ι R : Type*) := List ι → R

namespace NCSeries

variable {ι R : Type*}

/-- Series form an additive commutative group under coefficientwise addition. -/
instance [AddCommGroup R] : AddCommGroup (NCSeries ι R) :=
  inferInstanceAs (AddCommGroup (List ι → R))

/-- The coefficient of a series at a word. -/
def coeff (f : NCSeries ι R) (w : List ι) : R := f w

/-- Series with the same coefficients are equal. -/
@[ext] theorem ext {f g : NCSeries ι R} (h : ∀ w, f.coeff w = g.coeff w) : f = g := funext h

section Ring

variable [Ring R]

/-- The product of series: the coefficient at `w` sums `f(u) g(v)` over the factorizations
`w = u v`. -/
instance : Mul (NCSeries ι R) :=
  ⟨fun f g w => ∑ i ∈ range (w.length + 1), f (w.take i) * g (w.drop i)⟩

/-- The series `1`: coefficient `1` at the empty word. -/
instance : One (NCSeries ι R) := ⟨fun w => if w = [] then 1 else 0⟩

/-- The coefficient of a product at `w` sums `f(u) g(v)` over the factorizations `w = u v`. -/
theorem coeff_mul (f g : NCSeries ι R) (w : List ι) :
    (f * g).coeff w = ∑ i ∈ range (w.length + 1), f.coeff (w.take i) * g.coeff (w.drop i) :=
  rfl

/-- The coefficients of `1`. -/
theorem coeff_one (w : List ι) : (1 : NCSeries ι R).coeff w = if w = [] then 1 else 0 := rfl

/-- Coefficients of a sum. -/
@[simp] theorem coeff_add (f g : NCSeries ι R) (w : List ι) :
    (f + g).coeff w = f.coeff w + g.coeff w := rfl

/-- Coefficients of a negation. -/
@[simp] theorem coeff_neg (f : NCSeries ι R) (w : List ι) : (-f).coeff w = -f.coeff w := rfl

/-- Coefficients of a difference. -/
@[simp] theorem coeff_sub (f g : NCSeries ι R) (w : List ι) :
    (f - g).coeff w = f.coeff w - g.coeff w := rfl

/-- Coefficients of the zero series. -/
@[simp] theorem coeff_zero (w : List ι) : (0 : NCSeries ι R).coeff w = 0 := rfl

private theorem one_mul' (f : NCSeries ι R) : 1 * f = f := by
  ext w
  rw [coeff_mul, sum_eq_single 0]
  · simp [coeff_one]
  · intro i hi hi0
    have hne : w.take i ≠ [] := by
      rw [Ne, List.take_eq_nil_iff]
      rintro (h | h)
      · exact hi0 h
      · subst h; simp at hi; exact hi0 hi
    rw [coeff_one, ite_eq_right hne, zero_mul]
  · simp

private theorem mul_one' (f : NCSeries ι R) : f * 1 = f := by
  ext w
  rw [coeff_mul, sum_eq_single w.length]
  · simp [coeff_one]
  · intro i hi hin
    have hne : w.drop i ≠ [] := by
      rw [Ne, List.drop_eq_nil_iff]
      have := mem_range.mp hi
      omega
    rw [coeff_one, ite_eq_right hne, mul_zero]
  · simp

private theorem mul_assoc' (f g h : NCSeries ι R) : f * g * h = f * (g * h) := by
  ext w
  set n := w.length
  have lhs : (f * g * h).coeff w = ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1),
      f.coeff (w.take j) * g.coeff ((w.drop j).take (i - j)) * h.coeff (w.drop i) := by
    rw [coeff_mul]
    refine sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [coeff_mul, sum_mul, List.length_take, min_eq_left hin]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [List.take_take, min_eq_left hji, List.drop_take]
  have rhs : (f * (g * h)).coeff w = ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1 - j),
      f.coeff (w.take j) * g.coeff ((w.drop j).take k) * h.coeff (w.drop (j + k)) := by
    rw [coeff_mul]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [coeff_mul, mul_sum, List.length_drop]
    have : n - j + 1 = n + 1 - j := by omega
    rw [this]
    refine sum_congr rfl fun k _ => ?_
    rw [List.drop_drop, mul_assoc]
  rw [lhs, rhs]
  simp only [range_eq_Ico]
  rw [← sum_Ico_Ico_comm 0 (n + 1)
    (fun j i => f.coeff (w.take j) * g.coeff ((w.drop j).take (i - j)) * h.coeff (w.drop i))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_Ico_eq_sum_range, range_eq_Ico]
  refine sum_congr rfl fun k _ => ?_
  simp only [add_tsub_cancel_left]

/-- Series in noncommuting variables form a ring. -/
instance instRing : Ring (NCSeries ι R) where
  __ := (inferInstance : AddCommGroup (NCSeries ι R))
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  zero_mul f := by ext w; simp [coeff_mul]
  mul_zero f := by ext w; simp [coeff_mul]
  left_distrib f g h := by ext w; simp [coeff_mul, mul_add, sum_add_distrib]
  right_distrib f g h := by ext w; simp [coeff_mul, add_mul, sum_add_distrib]

/-- The constant coefficient of a product is the product of the constant coefficients. -/
theorem coeff_mul_nil (f g : NCSeries ι R) : (f * g).coeff [] = f.coeff [] * g.coeff [] := by
  simp [coeff_mul]

end Ring

end NCSeries

/-- Words in the noncommuting variables, ordered first by degree and then by dictionary order of
the indices. -/
def NCMonomial (ι : Type*) := List ι

namespace NCMonomial

variable {ι : Type*}

/-- The underlying word of a monomial. -/
def toList (μ : NCMonomial ι) : List ι := μ

/-- The monomial of a word. -/
def ofList (w : List ι) : NCMonomial ι := w

/-- The word of the monomial of a word is the word. -/
@[simp] theorem toList_ofList (w : List ι) : (ofList w).toList = w := rfl

/-- The monomial of the word of a monomial is the monomial. -/
@[simp] theorem ofList_toList (μ : NCMonomial ι) : ofList μ.toList = μ := rfl

/-- The key `(degree, word)`; its lexicographic order is the monomial order. -/
def key (μ : NCMonomial ι) : Lex (ℕ × List ι) := toLex (μ.toList.length, μ.toList)

/-- Monomials are determined by their keys. -/
theorem key_injective : Function.Injective (key (ι := ι)) := fun _ _ h =>
  congrArg (fun p => (ofLex p).2) h

variable [LinearOrder ι]

/-- The monomial order: by degree, then dictionary order of the indices. -/
instance : LinearOrder (NCMonomial ι) := LinearOrder.lift' key key_injective

/-- The monomial order is the shortlex order on words. -/
theorem lt_iff_shortlex (μ ν : NCMonomial ι) :
    μ < ν ↔ List.Shortlex (· < ·) μ.toList ν.toList := by
  change key μ < key ν ↔ _
  rw [key, key, Prod.Lex.toLex_lt_toLex, List.shortlex_def]
  rfl

/-- The monomial order is well founded for well-ordered indices. -/
instance [WellFoundedLT ι] : WellFoundedLT (NCMonomial ι) :=
  Subrelation.wf (r := InvImage (List.Shortlex (· < ·)) toList)
    (fun {μ ν} h => (lt_iff_shortlex μ ν).mp h)
    (InvImage.wf toList (List.Shortlex.wf wellFounded_lt))

/-- Monomials of smaller degree come first. -/
theorem lt_of_length_lt {μ ν : NCMonomial ι} (h : μ.toList.length < ν.toList.length) :
    μ < ν :=
  (lt_iff_shortlex _ _).mpr (List.Shortlex.of_length_lt h)

end NCMonomial

namespace NCSeries

variable {ι R : Type*} [LinearOrder ι] [Ring R]

open Finset NCMonomial

/-- Multiplying on the left by a series with constant term `1` does not change the coefficients
at monomials `ν ≤ μ` if the series vanishes below `μ`. -/
theorem coeff_mul_left_of_lower {h d : NCSeries ι R} (hh : h.coeff [] = 1) {μ : NCMonomial ι}
    (hd : ∀ ν : NCMonomial ι, ν < μ → d.coeff ν.toList = 0) {ν : NCMonomial ι} (hν : ν ≤ μ) :
    (h * d).coeff ν.toList = d.coeff ν.toList := by
  rw [coeff_mul, sum_eq_single 0]
  · simp [hh]
  · intro i hi hi0
    have hlen : (ofList (ν.toList.drop i)).toList.length < ν.toList.length := by
      have := mem_range.mp hi
      rw [toList_ofList, List.length_drop]
      omega
    have := hd _ (lt_of_lt_of_le (lt_of_length_lt hlen) hν)
    rw [toList_ofList] at this
    rw [this, mul_zero]
  · simp

/-- Multiplying on the right by a series with constant term `1` does not change the coefficients
at monomials `ν ≤ μ` if the series vanishes below `μ`. -/
theorem coeff_mul_right_of_lower {h d : NCSeries ι R} (hh : h.coeff [] = 1) {μ : NCMonomial ι}
    (hd : ∀ ν : NCMonomial ι, ν < μ → d.coeff ν.toList = 0) {ν : NCMonomial ι} (hν : ν ≤ μ) :
    (d * h).coeff ν.toList = d.coeff ν.toList := by
  rw [coeff_mul, sum_eq_single ν.toList.length]
  · simp [hh]
  · intro i hi hin
    have hlen : (ofList (ν.toList.take i)).toList.length < ν.toList.length := by
      have := mem_range.mp hi
      rw [toList_ofList, List.length_take]
      omega
    have := hd _ (lt_of_lt_of_le (lt_of_length_lt hlen) hν)
    rw [toList_ofList] at this
    rw [this, zero_mul]
  · simp

end NCSeries

end SkewFields
