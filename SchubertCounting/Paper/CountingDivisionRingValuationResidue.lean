module

public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Congruence.Basic

/-! # Integral elements and reduction for a valued division ring -/

@[expose] public section

namespace Counting

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

variable (ν : AddValuation D (WithTop Γ))

/-- An element is integral exactly when its valuation is nonnegative. -/
theorem divisionRingInteger_iff (x : D) : x ∈ ν.toValuation.integer ↔ 0 ≤ ν x := Iff.rfl

/-- The positive-value ideal of the valuation ring, including the zero element. -/
def divisionRingPositiveIdeal : TwoSidedIdeal ν.toValuation.integer :=
  TwoSidedIdeal.mk' {x | 0 < ν (x : D)}
    (by change 0 < ν (0 : D); simp)
    (by
      intro x y hx hy
      change 0 < ν ((x : D) + (y : D))
      exact (lt_min hx hy).trans_le (ν.map_add _ _))
    (by
      intro x hx
      change 0 < ν (-(x : D))
      rwa [ν.map_neg])
    (by
      intro x y hy
      change 0 < ν ((x : D) * (y : D))
      rw [ν.map_mul, add_comm]
      exact hy.trans_le (le_add_of_nonneg_right x.property))
    (by
      intro x y hx
      change 0 < ν ((x : D) * (y : D))
      rw [ν.map_mul]
      exact hx.trans_le (le_add_of_nonneg_right y.property))

/-- The residue ring of a valued division ring is the quotient by positive-value elements. -/
abbrev divisionRingResidue := (divisionRingPositiveIdeal ν).ringCon.Quotient

/-- Reduction from integral elements to the residue ring. -/
def divisionRingReduce : ν.toValuation.integer →+* divisionRingResidue ν :=
  (divisionRingPositiveIdeal ν).ringCon.mk'

/-- An integral element reduces to zero exactly when its valuation is positive. -/
@[simp]
theorem divisionRingReduce_eq_zero_iff (x : ν.toValuation.integer) :
    divisionRingReduce ν x = 0 ↔ 0 < ν (x : D) := by
  change (divisionRingPositiveIdeal ν).ringCon.mk' x = 0 ↔ _
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk', divisionRingPositiveIdeal,
      TwoSidedIdeal.mem_mk']
  rfl

/-- The residue division ring is nontrivial. -/
instance : Nontrivial (divisionRingResidue ν) := by
  refine ⟨⟨divisionRingReduce ν 1, 0, fun h => ?_⟩⟩
  have hp := (divisionRingReduce_eq_zero_iff ν 1).mp h
  simp only [Subring.coe_one, ν.map_one, lt_self_iff_false] at hp

/-- A scalar in the valuation ring reduces to a unit precisely at value zero. -/
theorem divisionRingReduce_isUnit_iff (x : ν.toValuation.integer) :
    IsUnit (divisionRingReduce ν x) ↔ ν (x : D) = 0 := by
  constructor
  · intro hu
    rcases lt_or_eq_of_le (show 0 ≤ ν (x : D) from x.property) with hp | he
    · exact (not_isUnit_zero ((divisionRingReduce_eq_zero_iff ν x).mpr hp ▸ hu)).elim
    · exact he.symm
  · intro h
    have hx : (x : D) ≠ 0 := by
      intro hz
      simp [hz] at h
    let y : ν.toValuation.integer := ⟨(x : D)⁻¹, by
      change 0 ≤ ν ((x : D)⁻¹)
      rw [ν.map_inv, h, neg_zero]⟩
    have hxy : x * y = 1 := Subtype.ext (mul_inv_cancel₀ hx)
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx)
    exact (show IsUnit x from ⟨⟨x, y, hxy, hyx⟩, rfl⟩).map (divisionRingReduce ν)

/-- A least-valued nonzero pivot divides all entries on the left within the valuation ring. -/
theorem divisionRingInteger_inv_mul {a x : D} (ha : a ≠ 0) (h : ν a ≤ ν x) :
    a⁻¹ * x ∈ ν.toValuation.integer := by
  by_cases hx : x = 0
  · simp [hx]
  have hval : val0 ν a ≤ val0 ν x := by
    exact WithTop.coe_le_coe.mp (by rwa [coe_val0 ν ha, coe_val0 ν hx])
  rw [divisionRingInteger_iff, ← coe_val0 ν (mul_ne_zero (inv_ne_zero ha) hx),
    val0_mul ν (inv_ne_zero ha) hx, val0_inv ν ha, ← WithTop.coe_zero, WithTop.coe_le_coe]
  rw [add_comm, ← sub_eq_add_neg]
  exact sub_nonneg.mpr hval

/-- A least-valued nonzero pivot also divides all entries on the right within the valuation ring. -/
theorem divisionRingInteger_mul_inv {a x : D} (ha : a ≠ 0) (h : ν a ≤ ν x) :
    x * a⁻¹ ∈ ν.toValuation.integer := by
  have h' := (divisionRingInteger_iff ν (a⁻¹ * x)).mp (divisionRingInteger_inv_mul ν ha h)
  rw [divisionRingInteger_iff, ν.map_mul, add_comm, ← ν.map_mul]
  exact h'

end Counting
