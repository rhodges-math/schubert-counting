module

public import SchubertCounting.Paper.CountingCharTwoCyclicScalar
public import SchubertCounting.Paper.CountingCharTwoRealCriterion

/-! # The scalar cyclic endpoint in characteristic zero -/

@[expose] public section

namespace Counting.GaussSeries

open Matrix Incidence MvPolynomial
open WithTop.LinearOrderedAddCommGroup

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}
variable (u v w : Equiv.Perm (Fin n))

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w
local notation "Q" => Fin (numParams a a′ z)
local notation "V" => ScalarGraphVar a a′ z
local notation "RF" => FractionRing (MvPolynomial V F)

private theorem intPoly_gauss_at_zero (p : ℕ) [Fact p.Prime]
    (c : (V →₀ ℕ) →+ ℝ) (f : MvPolynomial V ℤ) (hf : f ≠ 0) :
    weightedGauss (zeroConstantValuation (K := F)) c (f.map (Int.castRingHom F)) =
      ↑(integralPadicMin p c hf 0) := by
  rw [← weightedGauss_integralPadicMin p c hf le_rfl]
  classical
  rw [weightedGauss, weightedGauss, support_map_of_injective _ Int.cast_injective,
    support_map_of_injective _ Int.cast_injective]
  refine Finset.inf_congr rfl fun e he => ?_
  have hc := mem_support_iff.mp he
  have hF : (f.coeff e : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hQ : (f.coeff e : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [weightedTerm, weightedTerm, coeff_map, coeff_map]
  change zeroConstantValuation (f.coeff e : F) + ↑(c e) =
    scaledPadicVal p 0 le_rfl (f.coeff e : ℚ) + ↑(c e)
  rw [zeroConstantValuation_of_ne hF, scaledPadicVal_apply p hQ, zero_mul, WithTop.coe_zero]

/-- The fixed scalar endpoint in characteristic zero is precisely the original real Cramer test. -/
theorem scalarCyclicMinTest_iff_at_zero (p : ℕ) [Fact p.Prime]
    (L : Label n (numParams a a′ z)) (W : Q → ℝ) (T : AllowedPos z → ℝ) (ω : LowerPos n → ℝ) :
    let β := Sum.elim W T ∘ (scalarCyclicVarEquiv u v w).symm
    ScalarMinGraphTest (weightedGaussFrac (zeroConstantValuation (K := F)) (gaussCosts β))
      (scalarCyclicIncidence (F := F) (u := u) (v := v) (w₀ := w)) (anchorRows z L)
      (fun q => β (Sum.inr (Sum.inr q))) ω ↔
        scalarGraphTestAtZero a a′ z L p (gaussCosts (Sum.elim W T)) ω := by
  classical
  refine (scalarCyclicMinTest_iff_integral (F := F) u v w L W T ω).trans ?_
  refine (scalarMinGraphTest_iff_cramer a a′ z L zeroConstantValuation W T ω).trans ?_
  let c := gaussCosts (Sum.elim W T)
  let ν : AddValuation RF (WithTop ℝ) := weightedGaussFrac zeroConstantValuation c
  let φ := scalarIntegralGraphMap (F := F) a a′ z
  let D := scalarGraphDen a a′ z L
  let N := scalarGraphNum a a′ z L
  have hφ : Function.Injective φ := by
    unfold φ scalarIntegralGraphMap
    exact
      (IsFractionRing.injective (MvPolynomial V F) RF).comp
        (MvPolynomial.map_injective (Int.castRingHom F) Int.cast_injective)
  have hv (f : MvPolynomial V ℤ) (hf : f ≠ 0) : ν (φ f) = ↑(integralPadicMin p c hf 0) := by
    change weightedGaussFrac zeroConstantValuation c (algebraMap (MvPolynomial V F) RF
      (f.map (Int.castRingHom F))) = _
    rw [weightedGaussFrac_algebraMap]
    exact intPoly_gauss_at_zero (F := F) u v w p c f hf
  change (φ D ≠ 0 ∧ ∀ e, ν (φ (N e) / φ D) = ↑(ω e)) ↔ scalarGraphTestAtZero a a′ z L p c ω
  constructor
  · rintro ⟨hD, ht⟩
    have hd := (map_ne_zero_iff φ hφ).mp hD
    have hn (e : LowerPos n) : N e ≠ 0 := by
      intro hz
      have he := ht e
      rw [hz, map_zero, zero_div, ν.map_zero] at he
      exact WithTop.top_ne_coe he
    refine ⟨hn, hd, funext fun e => ?_⟩
    have he := ht e
    rw [ν.map_div, hv (N e) (hn e), hv D hd, ← coe_sub, WithTop.coe_inj] at he
    exact he
  · rintro ⟨hn, hd, ht⟩
    refine ⟨(map_ne_zero_iff φ hφ).mpr hd, fun e => ?_⟩
    rw [ν.map_div, hv (N e) (hn e), hv D hd, ← coe_sub, WithTop.coe_inj]
    exact congrFun ht e

end Counting.GaussSeries
