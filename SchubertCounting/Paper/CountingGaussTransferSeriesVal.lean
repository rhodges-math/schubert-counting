module

public import SchubertCounting.SkewFields.MNSeriesInv
public import Mathlib.RingTheory.Valuation.Basic
public import Lean.Meta.CompletionName
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.ToFun

/-!
# Leading values of Malcev–Neumann series

The leading exponents of nonzero factors multiply without cancellation.
For an additive exponent group this gives a valuation on the corresponding
division ring of series.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Set Function

section Products

variable {G R : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  [Ring R] [NoZeroDivisors R]

omit [NoZeroDivisors R] in
/-- The product coefficient at the two leading exponents is the product of the
leading coefficients. -/
theorem coeff_order_mul_order (f g : MNSeries G R) :
    (f * g).coeff (f.order * g.order) = f.coeff f.order * g.coeff g.order := by
  rw [coeff_mul]
  rw [finsum_eq_single _ f.order]
  · simp
  · intro t ht
    by_contra hn
    have hf := order_le (left_ne_zero_of_mul hn)
    have hg := order_le (right_ne_zero_of_mul hn)
    have hle : t * g.order ≤ f.order * g.order := by
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using mul_le_mul_right hg t
    exact ht (le_antisymm (le_of_mul_le_mul_right' hle) hf)

/-- The leading exponent of a product is the product of the leading exponents. -/
theorem order_mul {f g : MNSeries G R} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order = f.order * g.order := by
  have h : (f * g).coeff (f.order * g.order) ≠ 0 := by
    rw [coeff_order_mul_order]
    exact mul_ne_zero (order_mem_support hf) (order_mem_support hg)
  have hn : f * g ≠ 0 := fun he => h (by simp [he])
  obtain ⟨a, ha, b, hb, hab⟩ := support_mul_subset f g (order_mem_support hn)
  refine le_antisymm (order_le h) ?_
  rw [← hab]
  exact mul_le_mul' (order_le ha) (order_le hb)

end Products

variable {Γ D : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [DivisionRing D]

/-- The order of a series in `WithTop Γ`, equal to `⊤` for the zero series. -/
noncomputable def leadingValFun (f : MNSeries (Multiplicative Γ) D) : WithTop Γ :=
  open scoped Classical in
  if f = 0 then ⊤ else ↑(Multiplicative.toAdd f.order)

omit [IsOrderedAddMonoid Γ] in
private theorem leadingValFun_of_ne {f : MNSeries (Multiplicative Γ) D} (hf : f ≠ 0) :
    leadingValFun f = ↑(Multiplicative.toAdd f.order) := by simp [leadingValFun, hf]

/-- The order of a sum is at least the minimum of the orders of the summands. -/
theorem leadingValFun_add (f g : MNSeries (Multiplicative Γ) D) :
    min (leadingValFun f) (leadingValFun g) ≤ leadingValFun (f + g) := by
  by_cases hf : f = 0
  · subst f
    rw [zero_add]
    exact min_le_right _ _
  by_cases hg : g = 0
  · subst g
    rw [add_zero]
    exact min_le_left _ _
  by_cases hfg : f + g = 0
  · simp [hfg, leadingValFun]
  rw [leadingValFun_of_ne hf, leadingValFun_of_ne hg, leadingValFun_of_ne hfg, min_le_iff]
  have hc := order_mem_support hfg
  by_cases h : f.coeff (f + g).order = 0
  · have hG : g.coeff (f + g).order ≠ 0 := by simpa [coeff_add, h] using hc
    have ho : g.order ≤ (f + g).order := order_le hG
    exact Or.inr (WithTop.coe_le_coe.mpr ho)
  · have ho : f.order ≤ (f + g).order := order_le h
    exact Or.inl (WithTop.coe_le_coe.mpr ho)

/-- The additive valuation given by the first exponent of a nonzero series. -/
noncomputable def leadingVal : AddValuation (MNSeries (Multiplicative Γ) D) (WithTop Γ) :=
  AddValuation.of leadingValFun (by simp [leadingValFun]) (by
    have h : (1 : MNSeries (Multiplicative Γ) D).order = 1 := by
      by_contra hn
      have hv := order_mem_support (one_ne_zero : (1 : MNSeries (Multiplicative Γ) D) ≠ 0)
      exact hv (by simp [coeff_one, hn])
    rw [leadingValFun_of_ne one_ne_zero, h]
    rfl) leadingValFun_add (by
      intro f g
      by_cases hf : f = 0
      · simp [hf, leadingValFun]
      by_cases hg : g = 0
      · simp [hg, leadingValFun]
      rw [leadingValFun_of_ne hf, leadingValFun_of_ne hg,
        leadingValFun_of_ne (mul_ne_zero hf hg), order_mul hf hg]
      rfl)

/-- The valuation of a nonzero series agrees with its leading exponent. -/
theorem leadingVal_apply_of_ne {f : MNSeries (Multiplicative Γ) D} (hf : f ≠ 0) :
    leadingVal f = ↑(Multiplicative.toAdd f.order) :=
  leadingValFun_of_ne hf

end Counting.GaussSeries
