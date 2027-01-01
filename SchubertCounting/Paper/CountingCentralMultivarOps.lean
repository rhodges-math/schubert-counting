module

public import SchubertCounting.Paper.CountingCentralMultivarOre

/-! # Polynomial certificates for central fraction operations

Comparing two fraction representations needs one common denominator.
Addition and ordered multiplication use only left Ore multiples. This yields
finite polynomial identities that can be transported through a tensor
evaluation subring.
-/

@[expose] public section

namespace Counting.CentralMultivar

open OreLocalization

noncomputable section

variable {D ι : Type*} [DivisionRing D] [Fintype ι]

local notation "P" => Polys D ι
local notation "F" => Frac D ι

/-- Adding cleared fractions can be certified by two scaled polynomial numerators. -/
theorem clear_left_add {x y : F} {p q p' q' : P} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : ofPoly q * x = ofPoly p) (h' : ofPoly q' * y = ofPoly p') :
    ∃ u v : P, u ≠ 0 ∧ v ≠ 0 ∧ u * q = v * q' ∧
      ofPoly (u * q) * (x + y) = ofPoly (u * p + v * p') := by
  obtain ⟨u, v, hu, huv⟩ := exists_common_left hq hq'
  have hv : v ≠ 0 := by
    intro hv
    exact mul_ne_zero hu hq (by rw [huv, hv, zero_mul])
  refine ⟨u, v, hu, hv, huv, ?_⟩
  rw [mul_add]
  conv_lhs => arg 2; rw [huv]
  rw [map_add, map_mul, map_mul, map_mul, map_mul, mul_assoc, mul_assoc, h, h']

end

end Counting.CentralMultivar
