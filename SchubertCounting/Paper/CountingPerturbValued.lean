import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Integral power series over a valued field

The setting of §4 for Taylor coefficients. `K` is a field with an additive valuation
`v : AddValuation K Γ₀`. A formal power series in commuting indeterminates `σ` over `K` is
*integral* when all its Taylor coefficients have nonnegative value, and it *reduces to zero*
when all its coefficients have positive value. Two integral series have the same reduction when
their difference reduces to zero.

* `intSeries v σ`: the subring of integral series.
* `IsPosSeries v f`: `f` reduces to zero; stable under sums and under products with integral
  series.
* `isPosSeries_C`, `C_mem_intSeries`: constants.
-/

namespace Counting

open MvPowerSeries

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable (v : AddValuation K Γ₀) (σ : Type*)

/-- The subring of power series in the variables `σ` over `K` whose Taylor coefficients are all
integral (have nonnegative value). -/
def intSeries : Subring (MvPowerSeries σ K) where
  carrier := {f | ∀ n, 0 ≤ v (coeff n f)}
  mul_mem' {f g} hf hg n := by
    classical
    rw [coeff_mul]
    refine AddValuation.map_le_sum v fun x _ => ?_
    rw [AddValuation.map_mul]
    exact add_nonneg (hf _) (hg _)
  one_mem' n := by
    classical
    rw [coeff_one]
    split_ifs
    · rw [AddValuation.map_one]
    · rw [AddValuation.map_zero]; exact le_top
  add_mem' {f g} hf hg n := by
    rw [map_add]
    exact AddValuation.map_le_add v (hf n) (hg n)
  zero_mem' n := by rw [map_zero, AddValuation.map_zero]; exact le_top
  neg_mem' {f} hf n := by rw [map_neg, AddValuation.map_neg]; exact hf n

variable {v σ}

/-- Membership in the integral series: every Taylor coefficient has nonnegative value. -/
theorem mem_intSeries {f : MvPowerSeries σ K} :
    f ∈ intSeries v σ ↔ ∀ n, 0 ≤ v (coeff n f) := Iff.rfl

/-- A constant series is integral when the constant is. -/
theorem C_mem_intSeries {c : K} (hc : 0 ≤ v c) : C c ∈ intSeries v σ := by
  classical
  intro n
  rw [coeff_C]
  split_ifs
  · exact hc
  · rw [AddValuation.map_zero]; exact le_top

variable (v) in
/-- A power series *reduces to zero*: all its Taylor coefficients have positive value. -/
def IsPosSeries (f : MvPowerSeries σ K) : Prop := ∀ n, 0 < v (coeff n f)

/-- A series reducing to zero is integral. -/
theorem IsPosSeries.mem {f : MvPowerSeries σ K} (hf : IsPosSeries v f) :
    f ∈ intSeries v σ :=
  fun n => (hf n).le

/-- The zero series reduces to zero. -/
theorem isPosSeries_zero : IsPosSeries v (0 : MvPowerSeries σ K) := fun n => by
  rw [map_zero, AddValuation.map_zero]; exact LinearOrderedAddCommGroupWithTop.top_pos

/-- Series reducing to zero are closed under addition. -/
theorem IsPosSeries.add {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : IsPosSeries v g) : IsPosSeries v (f + g) := fun n => by
  rw [map_add]; exact AddValuation.map_lt_add v (hf n) (hg n)

/-- Series reducing to zero are closed under negation. -/
theorem IsPosSeries.neg {f : MvPowerSeries σ K} (hf : IsPosSeries v f) :
    IsPosSeries v (-f) := fun n => by rw [map_neg, AddValuation.map_neg]; exact hf n

/-- Series reducing to zero are closed under subtraction. -/
theorem IsPosSeries.sub {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : IsPosSeries v g) : IsPosSeries v (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- A finite sum of series reducing to zero reduces to zero. -/
theorem isPosSeries_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ K}
    (hf : ∀ i ∈ s, IsPosSeries v (f i)) : IsPosSeries v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isPosSeries_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A series reducing to zero times an integral series reduces to zero. -/
theorem IsPosSeries.mul_right {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : g ∈ intSeries v σ) : IsPosSeries v (f * g) := fun n => by
  classical
  rw [coeff_mul]
  refine AddValuation.map_lt_sum v LinearOrderedAddCommGroupWithTop.zero_ne_top fun x _ => ?_
  rw [AddValuation.map_mul]
  exact lt_of_lt_of_le (hf _) (le_add_of_nonneg_right (hg _))

/-- An integral series times a series reducing to zero reduces to zero. -/
theorem IsPosSeries.mul_left {f g : MvPowerSeries σ K} (hf : IsPosSeries v f)
    (hg : g ∈ intSeries v σ) : IsPosSeries v (g * f) := by
  rw [mul_comm]; exact hf.mul_right hg

/-- A constant of positive value reduces to zero. -/
theorem isPosSeries_C {c : K} (hc : 0 < v c) : IsPosSeries v (C c : MvPowerSeries σ K) := by
  classical
  intro n
  rw [coeff_C]
  split_ifs
  · exact hc
  · rw [AddValuation.map_zero]; exact LinearOrderedAddCommGroupWithTop.top_pos

/-- Two integral series whose differences from a third reduce to zero have difference reducing
to zero. -/
theorem IsPosSeries.trans {f g k : MvPowerSeries σ K} (h₁ : IsPosSeries v (f - g))
    (h₂ : IsPosSeries v (g - k)) : IsPosSeries v (f - k) := by
  have := h₁.add h₂
  rwa [sub_add_sub_cancel] at this

end Counting
