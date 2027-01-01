module

public import SchubertCounting.Paper.CountingOrderInterpWeighted
public import SchubertCounting.Paper.CountingOrderDigitDouble

/-! # The starred sample updates each letter cost by a signed digit -/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {D E : Type*} [DivisionRing D] [DivisionRing E]

/-- Doubling the Laurent exponent commutes with extending the ground coefficients. -/
theorem sampleDouble_mapL (α : D →+* E) (a : Laur D) :
    orderLaurDouble (mapL α a) = mapL α (orderLaurDouble a) := by
  apply laur_ext
  intro i
  simp only [orderLaurDouble_coeff, coeffL_mapL]
  split_ifs <;> simp

/-- Doubling the Laurent exponent fixes constants. -/
theorem sampleDouble_C (a : D) : orderLaurDouble (MNSeries.C a : Laur D) = MNSeries.C a := by
  apply laur_ext
  intro i
  rw [orderLaurDouble_coeff, coeffL_C]
  by_cases h : i = 0
  · simp [h, coeffL_C]
  · by_cases hi : i % 2 = 0
    · simp [h, hi, coeffL_C, show i / 2 ≠ 0 by omega]
    · simp [h, hi, coeffL_C]

private theorem samplePiOne_zpow (d : Fin 3) :
    (piPow 1 : Laur E) ^ ((d.val : ℤ) - 1) = piPow ((d.val : ℤ) - 1) := by
  have h : (piPow 1 : Laur E)⁻¹ = piPow (-1) := inv_eq_of_mul_eq_one_right (by
    rw [piPow_mul, show (1 : ℤ) + -1 = 0 by decide, piPow_zero])
  fin_cases d <;> norm_num [piPow_zero, h]

private theorem sampleStarVar_zpow (l : E) (d : Fin 3) :
    ((MNSeries.C l : Laur E) * piPow 1) ^ ((d.val : ℤ) - 1) =
      (MNSeries.C l : Laur E) ^ ((d.val : ℤ) - 1) * piPow ((d.val : ℤ) - 1) := by
  have hc : Commute (MNSeries.C l : Laur E) (piPow 1) := (piPow_comm 1 _).symm
  rw [hc.mul_zpow, samplePiOne_zpow]

variable {k K ι κ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrder ι] [WellFoundedLT ι] [LinearOrder κ] [WellFoundedLT κ]
  [Fintype ι] [Fintype κ]

local notation "D₀" => TwoGroupField k ι κ
local notation "E₀" => TwoGroupField K ι κ
local notation "φ" => (TwoGroupField.extend (algebraMap k K) : D₀ →+* E₀)

/-- Double the old exponents and add the new signed digit to each indexed term. -/
noncomputable def sampleDigitReweight {s : ℕ}
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur k)) (d : ι ⊕ κ → Fin 3) :
    Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur k)
  | none => (C none).map orderLaurDouble
  | some t => fun i j => orderLaurDouble (C (some t) i j) * piPow (((d t).val : ℤ) - 1)

end Counting
