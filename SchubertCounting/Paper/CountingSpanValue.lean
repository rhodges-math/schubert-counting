module

public import SchubertCounting.Paper.CountingLabelPositions
public import Mathlib.RingTheory.Valuation.Basic
public import Lean.Meta.CompletionName
public import Lean.Meta.Transform
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun

/-! # Finite values of elements in a valued division ring -/

@[expose] public section

namespace Counting

variable {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The additive value of a nonzero element, extended by zero at zero. -/
def val0 (ν : AddValuation K (WithTop Γ)) (x : K) : Γ := (ν x).untopD 0

/-- The finite value agrees with the extended value on nonzero elements. -/
theorem coe_val0 (ν : AddValuation K (WithTop Γ)) {x : K} (hx : x ≠ 0) :
    ((val0 ν x : Γ) : WithTop Γ) = ν x := by
  have hz := ν.ne_top_iff.mpr hx
  unfold val0
  cases h : ν x with
  | top => exact (hz h).elim
  | coe v => rfl

/-- The chosen finite value at zero. -/
@[simp]
theorem val0_zero (ν : AddValuation K (WithTop Γ)) : val0 ν 0 = 0 := by
  simp [val0]

/-- The value of the identity. -/
@[simp]
theorem val0_one (ν : AddValuation K (WithTop Γ)) : val0 ν 1 = 0 := by
  simp [val0]

/-- Negating an element preserves its value. -/
@[simp]
theorem val0_neg (ν : AddValuation K (WithTop Γ)) (x : K) : val0 ν (-x) = val0 ν x := by
  simp [val0]

/-- Finite values add under multiplication of nonzero elements. -/
theorem val0_mul (ν : AddValuation K (WithTop Γ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    val0 ν (x * y) = val0 ν x + val0 ν y := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 ν (mul_ne_zero hx hy), WithTop.coe_add, coe_val0 ν hx, coe_val0 ν hy, ν.map_mul]

/-- The value changes sign under inversion of a nonzero element. -/
theorem val0_inv (ν : AddValuation K (WithTop Γ)) {x : K} (hx : x ≠ 0) :
    val0 ν x⁻¹ = -val0 ν x := by
  have h := val0_mul ν hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, val0_one] at h
  exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h.symm)

/-- In a difference with unequal values the cheaper term gives the value. -/
theorem val0_sub_of_lt (ν : AddValuation K (WithTop Γ)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : val0 ν x < val0 ν y) :
    x - y ≠ 0 ∧ val0 ν (x - y) = val0 ν x := by
  have hlt : ν x < ν y := by
    rw [← coe_val0 ν hx, ← coe_val0 ν hy]
    exact WithTop.coe_lt_coe.mpr h
  have hv := ν.map_sub_eq_of_lt_left hlt
  have hne : x - y ≠ 0 := ν.ne_top_iff.mp (hv.trans_ne (ν.ne_top_iff.mpr hx))
  refine ⟨hne, WithTop.coe_inj.mp ?_⟩
  rwa [coe_val0 ν hne, coe_val0 ν hx]

/-- Among the three summands of a zero sum at least two have the same value. -/
theorem val_two_eq_of_add_eq_zero (ν : AddValuation K (WithTop Γ)) {a b c : K}
    (h₀ : a + b + c = 0) : ν a = ν b ∨ ν b = ν c ∨ ν c = ν a := by
  have hc : c = -(a + b) := eq_neg_of_add_eq_zero_right h₀
  rw [hc, ν.map_neg]
  rcases lt_trichotomy (ν a) (ν b) with h | h | h
  · exact Or.inr (Or.inr (ν.map_add_eq_of_lt_left h))
  · exact Or.inl h
  · exact Or.inr (Or.inl (ν.map_add_eq_of_lt_right h).symm)

variable {n : ℕ}

/-- The strictly Monge inequalities on the lower triangular positions. -/
def IsStrictMongeValue (ω : LowerPos n → Γ) : Prop :=
  ∀ (i k j l : Fin n) (hjl : j < l) (hli : l ≤ i) (hik : i < k),
    ω (LowerPos.mk i j (hjl.le.trans hli)) + ω (LowerPos.mk k l (hli.trans hik.le)) <
      ω (LowerPos.mk i l hli) + ω (LowerPos.mk k j (hjl.le.trans (hli.trans hik.le)))

/-- A correction from a lower row and a later column has strictly higher value. -/
theorem IsStrictMongeValue.lt_correction {ω : LowerPos n → Γ} (h : IsStrictMongeValue ω)
    {i k j l : Fin n} (hjl : j < l) (hli : l ≤ i) (hik : i < k) :
    ω (LowerPos.mk i j (hjl.le.trans hli)) <
      ω (LowerPos.mk i l hli) - ω (LowerPos.mk k l (hli.trans hik.le)) +
        ω (LowerPos.mk k j (hjl.le.trans (hli.trans hik.le))) := by
  rw [sub_add_eq_add_sub, lt_sub_iff_add_lt]
  exact h i k j l hjl hli hik

end Counting
