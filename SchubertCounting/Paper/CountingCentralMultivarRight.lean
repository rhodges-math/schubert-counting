module

public import SchubertCounting.Paper.CountingCentralMultivarOre
public import Mathlib.Algebra.MonoidAlgebra.Opposite

/-! # Right as well as left fractions of central polynomials -/

@[expose] public section

namespace Counting.CentralMultivar

open MulOpposite

variable {D σ : Type*} [DivisionRing D] [Fintype σ]

private def exponentUnop : (σ →₀ ℕ)ᵃᵒᵖ ≃+ (σ →₀ ℕ) where
  toEquiv := AddOpposite.opEquiv.symm
  map_add' u v := by
    change v.unop + u.unop = u.unop + v.unop
    exact add_comm _ _

/-- Left common multiples over the opposite ring give right common multiples. -/
theorem exists_common_right {p q : Polys D σ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ u v : Polys D σ, u ≠ 0 ∧ p * u = q * v := by
  let e : (Polys D σ)ᵐᵒᵖ ≃+* Polys Dᵐᵒᵖ σ :=
    AddMonoidAlgebra.opRingEquiv.trans (AddMonoidAlgebra.mapDomainRingEquiv Dᵐᵒᵖ exponentUnop)
  have hp' : e (op p) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (by simpa using hp)
  have hq' : e (op q) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (by simpa using hq)
  obtain ⟨u, v, hu, h⟩ := exists_common_left hp' hq'
  refine ⟨(e.symm u).unop, (e.symm v).unop, ?_, ?_⟩
  · intro hu'
    apply hu
    apply e.symm.injective
    exact unop_injective (by simpa using hu')
  · apply op_injective
    apply e.injective
    simpa only [op_mul, map_mul, op_unop, RingEquiv.apply_symm_apply] using h

/-- Every element of the division ring can be written with a right denominator. -/
theorem exists_clear_right (x : Frac D σ) :
    ∃ p q : Polys D σ, q ≠ 0 ∧ x * ofPoly q = ofPoly p := by
  obtain ⟨p, q, hq, he⟩ := exists_clear_left x
  have hqn : ofPoly q ≠ 0 := (map_ne_zero_iff ofPoly ofPoly_injective).mpr hq
  by_cases hp : p = 0
  · have hx : x = 0 := (mul_eq_zero.mp (he.trans (by rw [hp, map_zero]))).resolve_left hqn
    exact ⟨0, 1, one_ne_zero, by rw [hx, zero_mul, map_zero]⟩
  obtain ⟨u, v, hu, huv⟩ := exists_common_right hp hq
  refine ⟨v, u, hu, mul_left_cancel₀ hqn ?_⟩
  rw [← mul_assoc, he, ← map_mul, huv, map_mul]

end Counting.CentralMultivar
