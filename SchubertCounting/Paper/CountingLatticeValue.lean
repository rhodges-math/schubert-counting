import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Orders of Laurent series for the product bounds

* `lsMap f`: a ring map `A → B` applied to the coefficients of Laurent series.
* `eval_single_coeff`: substituting `π^{κ_i}` for the variables of an integer polynomial, the
  coefficient at `π^u` is the sum of the coefficients of the monomials of cost `u`.
-/

namespace Counting

open HahnSeries MvPolynomial

section Map

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A ring map applied to the coefficients of Laurent series. -/
noncomputable def lsMap (f : A →+* B) : LaurentSeries A →+* LaurentSeries B where
  toFun x := x.map f.toZeroHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

/-- The coefficients of `lsMap f x` are the images of those of `x`. -/
theorem lsMap_coeff (f : A →+* B) (x : LaurentSeries A) (u : ℤ) :
    (lsMap f x).coeff u = f (x.coeff u) := rfl

/-- `lsMap f` sends a monomial to a monomial. -/
theorem lsMap_single (f : A →+* B) (u : ℤ) (c : A) :
    lsMap f (single u c) = single u (f c) :=
  HahnSeries.map_single f.toZeroHom

/-- `lsMap f` sends constants to constants. -/
theorem lsMap_C (f : A →+* B) (c : A) : lsMap f (HahnSeries.C c) = HahnSeries.C (f c) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, lsMap_single]

end Map

section Val

variable {S : Type*} [CommRing S] {Γ₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ₀]
  (v : AddValuation S Γ₀)

/-- Natural numbers have nonnegative value. -/
theorem val_natCast_nonneg (k : ℕ) : 0 ≤ v (k : S) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact le_trans (le_min ih (by rw [v.map_one])) (v.map_add _ _)

private theorem val_intCast_nonneg (k : ℤ) : 0 ≤ v (k : S) := by
  cases k with
  | ofNat k => simpa using val_natCast_nonneg v k
  | negSucc k =>
    rw [Int.cast_negSucc, v.map_neg]
    exact_mod_cast val_natCast_nonneg v (k + 1)

/-- The value of a finite product is the sum of the values. -/
theorem val_prod {ι : Type*} (s : Finset ι) (f : ι → S) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.map_mul, ih]

end Val

section Laurent

variable {B : Type*} [CommRing B]

/-- A product of powers of monomials is the monomial of the weighted sum of exponents. -/
theorem prod_single_pow {σ : Type*} (κ : σ → ℤ) (m : σ →₀ ℕ) (s : Finset σ) :
    ∏ i ∈ s, single (κ i) (1 : B) ^ m i = single (∑ i ∈ s, m i • κ i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, single_pow, single_mul_single, one_pow,
      one_mul]

/-- **Substituting `π^{κ_i}`**: the coefficient at `π^u` collects the monomials of cost `u`. -/
theorem eval_single_coeff {σ : Type*} [Fintype σ] (κ : σ → ℤ) (P : MvPolynomial σ ℤ) (u : ℤ) :
    (eval₂ (Int.castRingHom (LaurentSeries B)) (fun i => single (κ i) (1 : B)) P).coeff u =
      ∑ m ∈ P.support, if ∑ i, m i • κ i = u then ((P.coeff m : ℤ) : B) else 0 := by
  rw [eval₂_eq', HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_single_pow, eq_intCast, ← map_intCast (HahnSeries.C (Γ := ℤ) (R := B)),
    HahnSeries.C_apply,
    single_mul_single, zero_add, mul_one, coeff_single]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

end Laurent

end Counting
