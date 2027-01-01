module

public import SchubertCounting.Paper.CountingLatticeSeries

/-!
# Orders, integrality and reduction in `D((π))`

Elementary facts about the Laurent series `D((π))` over a division ring `D` used for determinant
orders:

* `coeffL_mul`: the coefficient of a product is `∑_b x_b y_{a-b}`; `coeffL_mul_low`: if `x` and
  `y` vanish below `p` and `q`, their product vanishes below `p + q` and has coefficient
  `x_p y_q` at `p + q`;
* `piPow_comm`: `π` is central; `coeffL_piPow_mul`: multiplication by `π^j` shifts coefficients;
* `ordZ x`: the order of `x` as an integer (`ordL x = ordZ x` for `x ≠ 0`), additive on
  products (`ordZ_mul`);
* the integral series form a subring (`isIntL_mul`, `isIntL_add`, …), reduction is
  multiplicative (`redL_mul`), and an integral series with nonzero reduction has an integral
  inverse (`isIntL_inv`);
* `eq_piPow_mul_unit`: every nonzero `x` is `π^{ord x} u` with `u` integral of nonzero reduction.
-/

@[expose] public section

namespace Counting

open SkewFields

variable {D : Type*} [DivisionRing D]

/-- Series are determined by their coefficients. -/
theorem laur_ext {x y : Laur D} (h : ∀ a : ℤ, coeffL x a = coeffL y a) : x = y :=
  MNSeries.ext (funext fun g => h (Multiplicative.toAdd g))

/-- Exponent arithmetic in `Multiplicative ℤ`. -/
theorem ofAdd_inv_mul (j a : ℤ) :
    (Multiplicative.ofAdd j)⁻¹ * Multiplicative.ofAdd a = Multiplicative.ofAdd (a - j) := by
  rw [← ofAdd_neg, ← ofAdd_add]
  congr 1
  ring

/-- Coefficients are additive. -/
theorem coeffL_add (x y : Laur D) (a : ℤ) : coeffL (x + y) a = coeffL x a + coeffL y a := rfl

/-- Coefficients of a negative. -/
theorem coeffL_neg (x : Laur D) (a : ℤ) : coeffL (-x) a = -coeffL x a := rfl

/-- Coefficients of a difference. -/
theorem coeffL_sub (x y : Laur D) (a : ℤ) : coeffL (x - y) a = coeffL x a - coeffL y a := rfl

/-- The coefficients of `0` vanish. -/
theorem coeffL_zero (a : ℤ) : coeffL (0 : Laur D) a = 0 := rfl

/-- Coefficients of a finite sum. -/
theorem coeffL_sum {ι : Type*} (s : Finset ι) (f : ι → Laur D) (a : ℤ) :
    coeffL (∑ i ∈ s, f i) a = ∑ i ∈ s, coeffL (f i) a :=
  map_sum (MNSeries.coeffHom (Multiplicative.ofAdd a)) f s

/-- The coefficient of a product. -/
theorem coeffL_mul (x y : Laur D) (a : ℤ) :
    coeffL (x * y) a = ∑ᶠ b : ℤ, coeffL x b * coeffL y (a - b) := by
  rw [coeffL, MNSeries.coeff_mul, ← finsum_comp_equiv Multiplicative.ofAdd]
  refine finsum_congr fun b => ?_
  simp only [coeffL]
  rw [ofAdd_inv_mul]

/-- Products of series vanishing below `p` and `q`. -/
theorem coeffL_mul_low {x y : Laur D} {p q : ℤ} (hx : ∀ j < p, coeffL x j = 0)
    (hy : ∀ j < q, coeffL y j = 0) :
    (∀ c < p + q, coeffL (x * y) c = 0) ∧ coeffL (x * y) (p + q) = coeffL x p * coeffL y q := by
  constructor
  · intro c hc
    rw [coeffL_mul]
    refine finsum_eq_zero_of_forall_eq_zero fun b => ?_
    by_cases hb : b < p
    · rw [hx b hb, zero_mul]
    · rw [hy (c - b) (by omega), mul_zero]
  · rw [coeffL_mul, finsum_eq_single _ p fun b hb => ?_]
    · rw [show p + q - p = q by ring]
    · rcases lt_or_gt_of_ne hb with h | h
      · rw [hx b h, zero_mul]
      · rw [hy _ (by omega), mul_zero]

/-- The coefficient of `π^j x`. -/
theorem coeffL_piPow_mul (j : ℤ) (x : Laur D) (a : ℤ) :
    coeffL (piPow j * x) a = coeffL x (a - j) := by
  rw [coeffL, piPow, MNSeries.coeff_single_mul, one_mul, ofAdd_inv_mul]
  rfl

/-- The coefficient of `x π^j`. -/
theorem coeffL_mul_piPow (j : ℤ) (x : Laur D) (a : ℤ) :
    coeffL (x * piPow j) a = coeffL x (a - j) := by
  rw [coeffL, piPow, MNSeries.coeff_mul_single, mul_one, mul_comm, ofAdd_inv_mul]
  rfl

/-- **`π` is central.** -/
theorem piPow_comm (j : ℤ) (x : Laur D) : piPow j * x = x * piPow j :=
  laur_ext fun a => by rw [coeffL_piPow_mul, coeffL_mul_piPow]

/-- The coefficients of `π^j`. -/
theorem coeffL_piPow (j a : ℤ) : coeffL (piPow j : Laur D) a = if a = j then 1 else 0 := by
  have := coeffL_piPow_mul j (1 : Laur D) a
  rw [mul_one] at this
  rw [this, coeffL, MNSeries.coeff_one]
  by_cases h : a = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (by have := congrArg Multiplicative.toAdd h'; simp at this; omega)

/-- The coefficients of a constant. -/
theorem coeffL_C (c : D) (a : ℤ) : coeffL (MNSeries.C c : Laur D) a = if a = 0 then c else 0 := by
  rw [coeffL, MNSeries.C_apply, MNSeries.coeff_single]
  by_cases h : a = 0
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (by have := congrArg Multiplicative.toAdd h'; simpa using this)

/-- The coefficient of `c x` for a constant `c`. -/
theorem coeffL_C_mul (c : D) (x : Laur D) (a : ℤ) :
    coeffL (MNSeries.C c * x) a = c * coeffL x a := by
  rw [coeffL, MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one, one_mul]
  rfl

/-- The coefficient of `x c` for a constant `c`. -/
theorem coeffL_mul_C (x : Laur D) (c : D) (a : ℤ) :
    coeffL (x * MNSeries.C c) a = coeffL x a * c := by
  rw [coeffL, MNSeries.C_apply, MNSeries.coeff_mul_single, inv_one, mul_one]
  rfl

section Order

/-- The order of a series as an integer (`0` for the zero series). -/
noncomputable def ordZ (x : Laur D) : ℤ := Multiplicative.toAdd x.order

/-- The coefficient at the order of a nonzero series is nonzero. -/
theorem coeffL_ordZ {x : Laur D} (hx : x ≠ 0) : coeffL x (ordZ x) ≠ 0 :=
  MNSeries.order_mem_support hx

/-- Coefficients below the order vanish. -/
theorem coeffL_lt_ordZ {x : Laur D} {j : ℤ} (hj : j < ordZ x) : coeffL x j = 0 := by
  by_contra h
  exact absurd (Multiplicative.toAdd_le.mpr (MNSeries.order_le h)) (not_le.mpr hj)

/-- A nonzero coefficient bounds the order from above. -/
theorem ordZ_le {x : Laur D} {j : ℤ} (hj : coeffL x j ≠ 0) : ordZ x ≤ j :=
  Multiplicative.toAdd_le.mpr (MNSeries.order_le hj)

/-- The order of a nonzero series is its integer order. -/
theorem ordL_of_ne {x : Laur D} (hx : x ≠ 0) : ordL x = (ordZ x : WithTop ℤ) := by
  rw [ordL, ite_eq_right hx]
  rfl

/-- The order is characterized by the vanishing below it and a nonzero coefficient at it. -/
theorem ordZ_eq {x : Laur D} {p : ℤ} (hlow : ∀ j < p, coeffL x j = 0) (hp : coeffL x p ≠ 0) :
    ordZ x = p := by
  have h1 := ordZ_le hp
  have hx : x ≠ 0 := fun h => hp (by rw [h]; rfl)
  by_contra hne
  exact coeffL_ordZ hx (hlow _ (lt_of_le_of_ne h1 hne))

/-- **Orders add** under multiplication, and leading coefficients multiply. -/
theorem ordZ_mul {x y : Laur D} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordZ (x * y) = ordZ x + ordZ y ∧
      coeffL (x * y) (ordZ x + ordZ y) = coeffL x (ordZ x) * coeffL y (ordZ y) := by
  obtain ⟨hlow, hp⟩ := coeffL_mul_low (x := x) (y := y) (fun _ => coeffL_lt_ordZ)
    (fun _ => coeffL_lt_ordZ)
  exact ⟨ordZ_eq hlow (by rw [hp]; exact mul_ne_zero (coeffL_ordZ hx) (coeffL_ordZ hy)), hp⟩

end Order

section Integral

/-- Integral series are closed under addition. -/
theorem isIntL_add {x y : Laur D} (hx : IsIntL x) (hy : IsIntL y) : IsIntL (x + y) :=
  fun j hj => by rw [coeffL_add, hx j hj, hy j hj, add_zero]

/-- Integral series are closed under negation. -/
theorem isIntL_neg {x : Laur D} (hx : IsIntL x) : IsIntL (-x) :=
  fun j hj => by rw [coeffL_neg, hx j hj, neg_zero]

/-- Integral series are closed under subtraction. -/
theorem isIntL_sub {x y : Laur D} (hx : IsIntL x) (hy : IsIntL y) : IsIntL (x - y) :=
  fun j hj => by rw [coeffL_sub, hx j hj, hy j hj, sub_zero]

/-- Integral series are closed under multiplication. -/
theorem isIntL_mul {x y : Laur D} (hx : IsIntL x) (hy : IsIntL y) : IsIntL (x * y) :=
  fun j hj => (coeffL_mul_low (p := 0) (q := 0) hx hy).1 j (by omega)

/-- Integral series are closed under finite sums. -/
theorem isIntL_sum {ι : Type*} (s : Finset ι) {f : ι → Laur D} (h : ∀ i ∈ s, IsIntL (f i)) :
    IsIntL (∑ i ∈ s, f i) :=
  fun j hj => by rw [coeffL_sum]; exact Finset.sum_eq_zero fun i hi => h i hi j hj

/-- Constants are integral. -/
theorem isIntL_C (c : D) : IsIntL (MNSeries.C c : Laur D) :=
  fun j hj => by rw [coeffL_C, ite_eq_right (by omega)]

/-- Nonnegative powers of `π` are integral. -/
theorem isIntL_piPow {j : ℤ} (hj : 0 ≤ j) : IsIntL (piPow j : Laur D) :=
  fun a ha => by rw [coeffL_piPow, ite_eq_right (by omega)]

/-- **Reduction is multiplicative** on integral series. -/
theorem redL_mul {x y : Laur D} (hx : IsIntL x) (hy : IsIntL y) :
    redL (x * y) = redL x * redL y :=
  (coeffL_mul_low (p := 0) (q := 0) hx hy).2

/-- Reduction is additive. -/
theorem redL_add (x y : Laur D) : redL (x + y) = redL x + redL y := rfl

/-- The reduction of a constant is itself. -/
theorem redL_C (c : D) : redL (MNSeries.C c : Laur D) = c := by
  rw [redL, coeffL_C, ite_eq_left rfl]

/-- The reduction of `1` is `1`. -/
theorem redL_one : redL (1 : Laur D) = 1 := redL_C 1

/-- A nonzero series is integral exactly when its order is nonnegative. -/
theorem isIntL_iff_ordZ {x : Laur D} (hx : x ≠ 0) : IsIntL x ↔ 0 ≤ ordZ x := by
  constructor
  · intro h
    by_contra hneg
    exact coeffL_ordZ hx (h _ (by omega))
  · intro h j hj
    exact coeffL_lt_ordZ (by omega)

/-- An integral series with nonzero reduction has order `0`. -/
theorem ordZ_of_redL {x : Laur D} (hx : IsIntL x) (hr : redL x ≠ 0) : ordZ x = 0 :=
  ordZ_eq hx hr

/-- **An integral series with nonzero reduction has an integral inverse**, whose reduction is
the inverse of the reduction. -/
theorem isIntL_inv {x : Laur D} (hx : IsIntL x) (hr : redL x ≠ 0) :
    IsIntL x⁻¹ ∧ redL x⁻¹ = (redL x)⁻¹ := by
  have hx0 : x ≠ 0 := fun h => hr (by rw [h]; rfl)
  have hy0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
  obtain ⟨hord, -⟩ := ordZ_mul hx0 hy0
  rw [mul_inv_cancel₀ hx0, ordZ_of_redL hx hr] at hord
  have h1 : ordZ (1 : Laur D) = 0 := ordZ_of_redL (by
    have := isIntL_C (D := D) 1; rwa [map_one] at this) (by rw [redL_one]; exact one_ne_zero)
  have hint : IsIntL x⁻¹ := (isIntL_iff_ordZ hy0).mpr (by omega)
  refine ⟨hint, ?_⟩
  have := redL_mul hx hint
  rw [mul_inv_cancel₀ hx0, redL_one] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

/-- **Every nonzero series is `π^{ord x} u`** with `u` integral of nonzero reduction. -/
theorem eq_piPow_mul_unit {x : Laur D} (hx : x ≠ 0) :
    ∃ u : Laur D, IsIntL u ∧ redL u ≠ 0 ∧ x = piPow (ordZ x) * u := by
  refine ⟨piPow (-ordZ x) * x, fun j hj => ?_, ?_, ?_⟩
  · rw [coeffL_piPow_mul]; exact coeffL_lt_ordZ (by omega)
  · rw [redL, coeffL_piPow_mul, zero_sub, neg_neg]; exact coeffL_ordZ hx
  · rw [← mul_assoc, piPow_mul, add_neg_cancel, piPow_zero, one_mul]

end Integral

end Counting
