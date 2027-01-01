module

public import SchubertCounting.Paper.CountingResidueLabelFiber

/-! # Multiplicativity of the residue ratios in a label fiber -/

@[expose] public section

namespace Counting

open IsLocalRing

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {K Γ₀ : Type*} [Field K]
  [LinearOrderedCommGroupWithZero Γ₀]

local notation "σ" => Fin (numParams a a' z)

variable (v : Valuation K Γ₀) {T : Matrix (Fin n) (Fin n) K}
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O

/-- A quotient of two elements of equal valuation, with nonzero denominator, has valuation one. -/
theorem ratio_value_one {x y : K} (hx : x ≠ 0) (h : v y = v x) :
    v (y / x) = 1 := by
  rw [v.map_div, h, div_self (v.ne_zero_iff.mpr hx)]

/-- The quotient `y / x` of two elements of equal valuation, as an element of the valuation ring. -/
def ratioElement {x y : K} (hx : x ≠ 0) (h : v y = v x) : O :=
  ⟨y / x, (ratio_value_one v hx h).le⟩

/-- The quotient of two elements of equal valuation is a unit of the valuation ring. -/
theorem ratio_isUnit {x y : K} (hx : x ≠ 0) (h : v y = v x) :
    IsUnit (ratioElement v hx h) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [v.mem_maximalIdeal_iff]
  change ¬ v (y / x) < 1
  rw [ratio_value_one v hx h]
  exact lt_irrefl 1

/-- Ratios between corresponding coordinates of two points in a value fiber are units. -/
noncomputable def labelFiberRatioUnit {origin : σ → K}
    (q q' : LabelValueFiber (a := a) (a' := a') (z := z) v T origin) (i : σ) : Oˣ :=
  (ratio_isUnit v (q.property.1.1 i) ((q'.property.2 i).trans (q.property.2 i).symm)).unit

/-- The underlying field element of the unit ratio is the coordinate quotient. -/
theorem labelFiberRatioUnit_coe {origin : σ → K}
    (q q' : LabelValueFiber (a := a) (a' := a') (z := z) v T origin) (i : σ) :
    ((↑(labelFiberRatioUnit v q q' i) : O) : K) = q'.val i / q.val i :=
  congrArg (fun x : O => (x : K)) (IsUnit.unit_spec _)

/-- Reduction of the coordinate ratios gives a tuple of residue units. -/
noncomputable def labelFiberResidueRatio {origin : σ → K}
    (q q' : LabelValueFiber (a := a) (a' := a') (z := z) v T origin) (i : σ) : κˣ :=
  Units.map (residue O : O →* κ) (labelFiberRatioUnit v q q' i)

/-- Residue ratios multiply along consecutive changes of solution. -/
theorem labelFiberResidueRatio_mul {origin : σ → K}
    (q₀ q₁ q₂ : LabelValueFiber (a := a) (a' := a') (z := z) v T origin) :
    labelFiberResidueRatio v q₀ q₁ * labelFiberResidueRatio v q₁ q₂ =
      labelFiberResidueRatio v q₀ q₂ := by
  funext i
  change Units.map (residue O : O →* κ) (labelFiberRatioUnit v q₀ q₁ i) *
    Units.map (residue O : O →* κ) (labelFiberRatioUnit v q₁ q₂ i) =
      Units.map (residue O : O →* κ) (labelFiberRatioUnit v q₀ q₂ i)
  rw [← map_mul]
  apply congrArg (Units.map (residue O : O →* κ))
  apply Units.ext
  apply Subtype.ext
  change ((↑(labelFiberRatioUnit v q₀ q₁ i) : O) : K) *
    ((↑(labelFiberRatioUnit v q₁ q₂ i) : O) : K) =
      ((↑(labelFiberRatioUnit v q₀ q₂ i) : O) : K)
  rw [labelFiberRatioUnit_coe, labelFiberRatioUnit_coe, labelFiberRatioUnit_coe]
  calc
    _ = (q₂.val i / q₀.val i) * (q₁.val i / q₁.val i) := by ring
    _ = _ := by
      have hne : q₁.val i ≠ 0 := q₁.property.1.1 i
      exact (congrArg (fun t : K => (q₂.val i / q₀.val i) * t) (div_self hne)).trans (mul_one _)

end Counting
