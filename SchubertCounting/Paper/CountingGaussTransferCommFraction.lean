module

public import SchubertCounting.Paper.CountingGaussTransferSeriesBasis
public import SchubertCounting.Paper.CountingGaussTransferFraction
public import SchubertCounting.Paper.CountingTensorGaussCost
public import Mathlib.Basic.Real.Basic

/-!
# Weighted commutative fractions in the refined series field

This identifies the ordinary Gauss values used for generic split matrices
with the values of those matrices in the same series field used to split
the cyclic division algebra.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries MvPolynomial Multiplicative nonZeroDivisors
open WithTop.LinearOrderedAddCommGroup

variable {K ι : Type*} [Field K]

/-- The additive valuation which assigns zero to every nonzero constant. -/
noncomputable def zeroConstantValuation : AddValuation K (WithTop ℝ) :=
  AddValuation.of (fun a : K =>
    open scoped Classical in
    if a = 0 then ⊤ else 0)
    (by simp)
    (by simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · subst x
        simp
      by_cases hy : y = 0
      · subst y
        simp
      simp only [ite_eq_right hx, ite_eq_right hy, min_self]
      split_ifs <;> simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp [hx, hy, mul_ne_zero hx hy])

/-- The value of a nonzero coefficient is zero in the trivial coefficient valuation. -/
@[simp] theorem zeroConstantValuation_of_ne {a : K} (ha : a ≠ 0) :
    zeroConstantValuation a = 0 := by
  classical
  change (if a = 0 then (⊤ : WithTop ℝ) else 0) = 0
  simp [ha]

variable [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "G" => GaussRefinedGroup ℝ ι
local notation "E" => (ι →₀ ℕ)
local notation "S" => MNSeries (Multiplicative G) K

omit [Fintype ι] in
/-- Nonzero divisors of the polynomial ring become units in the refined ordered series. -/
theorem commPolynomialSeries_units (w : E →+ ℝ)
    (q : (MvPolynomial ι K)⁰) :
    IsUnit (centralMonoidAlgebraSeries (gaussRefinement w) (q : MvPolynomial ι K)) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
    (centralPolynomial_injective _ (gaussRefinement_injective w))).mpr
      (nonZeroDivisors.coe_ne_zero q))

/-- Embed ordinary commutative fractions into the refined ordered series. -/
noncomputable def commFractionSeries (w : E →+ ℝ) : FractionRing (MvPolynomial ι K) →+* S :=
  IsLocalization.lift (M := (MvPolynomial ι K)⁰) (commPolynomialSeries_units w)

omit [Fintype ι] in
/-- On polynomials the embedding is the series of the polynomial. -/
@[simp] theorem commFractionSeries_algebraMap (w : E →+ ℝ) (p : MvPolynomial ι K) :
    commFractionSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) p) =
      centralMonoidAlgebraSeries (gaussRefinement w) p :=
  IsLocalization.lift_eq _ _

omit [Fintype ι] in
/-- The embedding of commutative fractions is injective. -/
theorem commFractionSeries_injective (w : E →+ ℝ) :
    Function.Injective (commFractionSeries (K := K) w) :=
  (commFractionSeries w).injective

omit [Fintype ι] in
private theorem commPolynomialSeries_gauss (w : E →+ ℝ) (p : MvPolynomial ι K) :
    (leadingVal.map projectGauss rfl : AddValuation S (WithTop ℝ))
      (centralMonoidAlgebraSeries (gaussRefinement w) p) =
          weightedGauss zeroConstantValuation w p := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨d, hd, hRef, hMin⟩ := exists_gauss_minimum p.support (support_nonempty.mpr hp) w
  change projectGauss (leadingVal (centralMonoidAlgebraSeries (gaussRefinement w) p)) = _
  rw [leadingVal_centralPolynomial _ (gaussRefinement_injective w) p hd hRef]
  change (↑(w d) : WithTop ℝ) = weightedGauss zeroConstantValuation w p
  apply le_antisymm
  · apply (le_weightedGauss_iff _ _).mpr
    intro m
    by_cases hm : m ∈ p.support
    · rw [weightedTerm, zeroConstantValuation_of_ne (mem_support_iff.mp hm), zero_add]
      exact WithTop.coe_le_coe.mpr (hMin m hm)
    · simp [weightedTerm, notMem_support_iff.mp hm]
  · have he := weightedGauss_le_term zeroConstantValuation w p d
    rwa [weightedTerm, zeroConstantValuation_of_ne (mem_support_iff.mp hd), zero_add] at he

/-- The primary value of a commutative fraction's refined series is its
ordinary Gauss value. -/
theorem commFractionSeries_gauss (w : E →+ ℝ) (x : FractionRing (MvPolynomial ι K)) :
    (leadingVal.map projectGauss rfl : AddValuation S (WithTop ℝ)) (commFractionSeries w x) =
      weightedGaussFrac zeroConstantValuation w x := by
  obtain ⟨p, q, hpq⟩ := IsLocalization.exists_mk'_eq (MvPolynomial ι K)⁰ x
  let ν : AddValuation S (WithTop ℝ) := leadingVal.map projectGauss rfl
  have hq := IsLocalization.mk'_spec (FractionRing (MvPolynomial ι K)) p q
  have he : ν (commFractionSeries w x) =
      ν (commFractionSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) p)) -
        ν (commFractionSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) q.1)) := by
    have hq' := congrArg (commFractionSeries w) hq
    rw [hpq, map_mul] at hq'
    have hq₀ : commFractionSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) q.1) ≠ 0 :=
      (map_ne_zero_iff _ (commFractionSeries_injective w)).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.coe_ne_zero q))
    have hmul : commFractionSeries w x =
        commFractionSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) p) *
          (commFractionSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) q.1))⁻¹ := by
      rw [← hq', mul_assoc, mul_inv_cancel₀ hq₀, mul_one]
    conv_lhs => rw [hmul]
    rw [ν.map_mul, ν.map_inv, sub_eq_add_neg]
  rw [he, commFractionSeries_algebraMap, commFractionSeries_algebraMap,
    ← hpq, weightedGaussFrac_mk']
  exact congrArg₂ (· - ·) (commPolynomialSeries_gauss w p) (commPolynomialSeries_gauss w q.1)

end Counting.GaussSeries
