module

public import SchubertCounting.SkewFields.FreeExtensionMap
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Independence of extended constants

Extracting a coefficient at each of the two free groups reduces a
linear dependence over the original division ring to a linear dependence
of constants over the original ground field.
-/

@[expose] public section

namespace SkewFields

noncomputable section

namespace FreeExtension

variable {E F ι : Type*} [DivisionRing E] [DivisionRing F]
  [LinearOrder ι] [WellFoundedLT ι]

/-- Extract a word coefficient from the free extension. -/
def coeffAt (g : CostGroup ι 0) : FreeExtension E ι →+ E :=
  (MNSeries.coeffHom g).comp seriesIncl.toAddMonoidHom

/-- A constant left factor acts by left multiplication on each coefficient. -/
theorem coeffAt_coeffIncl_mul (g : CostGroup ι 0) (c : E) (x : FreeExtension E ι) :
    coeffAt g (coeffIncl c * x) = c * coeffAt g x := by
  change (MNSeries.C c * seriesIncl x).coeff g = c * (seriesIncl x).coeff g
  rw [MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one, one_mul]

/-- Extending the coefficient ring maps every word coefficient by the given homomorphism. -/
theorem coeffAt_mapCoeffs (φ : E →+* F) (g : CostGroup ι 0) (x : FreeExtension E ι) :
    coeffAt g (mapCoeffs φ x) = φ (coeffAt g x) := rfl

/-- The complete list of word coefficients determines an element of the free extension. -/
theorem eq_of_coeffAt_eq {x y : FreeExtension E ι}
    (h : ∀ g, coeffAt g x = coeffAt g y) : x = y :=
  Subtype.ext (MNSeries.ext (funext h))

end FreeExtension

namespace TwoGroupField

variable {k K ι κ : Type*} [Field k] [Field K]
  [LinearOrder ι] [WellFoundedLT ι] [LinearOrder κ] [WellFoundedLT κ]

/-- Extract a ground-field coefficient by first reading a second-group word,
then a first-group word. -/
def pairCoeff (g : CostGroup κ 0) (h : CostGroup ι 0) :
    TwoGroupField k ι κ →+ k :=
  (FreeExtension.coeffAt h).comp (FreeExtension.coeffAt g)

/-- Multiplying an extended series by a constant acts on its pair coefficients. -/
theorem pairCoeff_const_mul_extend (φ : k →+* K) (g : CostGroup κ 0) (h : CostGroup ι 0)
    (c : K) (x : TwoGroupField k ι κ) :
    pairCoeff g h (const c * extend φ x) = c * φ (pairCoeff g h x) := by
  change FreeExtension.coeffAt h (FreeExtension.coeffAt g
    (FreeExtension.coeffIncl (FreeExtension.coeffIncl c) *
      FreeExtension.mapCoeffs (FreeExtension.mapCoeffs φ) x)) =
    c * φ (FreeExtension.coeffAt h (FreeExtension.coeffAt g x))
  rw [FreeExtension.coeffAt_coeffIncl_mul, FreeExtension.coeffAt_mapCoeffs,
    FreeExtension.coeffAt_coeffIncl_mul, FreeExtension.coeffAt_mapCoeffs]

/-- The pair coefficients determine an element of the two-group division ring. -/
theorem eq_of_pairCoeff_eq {x y : TwoGroupField k ι κ}
    (h : ∀ g w, pairCoeff g w x = pairCoeff g w y) : x = y := by
  refine FreeExtension.eq_of_coeffAt_eq fun g => ?_
  exact FreeExtension.eq_of_coeffAt_eq (h g)

/-- Constants independent over the ground field are right-independent over both groups. -/
theorem const_rightIndependent {J : Type*} [Fintype J] [Algebra k K] {b : J → K}
    (hb : LinearIndependent k b) (x : J → TwoGroupField k ι κ)
    (hx : ∑ i, const (b i) * extend (algebraMap k K) (x i) = 0) : ∀ j, x j = 0 := by
  intro j
  apply eq_of_pairCoeff_eq
  intro g w
  rw [map_zero]
  have he := congrArg (pairCoeff (k := K) g w) hx
  simp only [map_sum, pairCoeff_const_mul_extend, map_zero] at he
  have hl : ∑ i, (pairCoeff g w (x i)) • b i = 0 := by
    simpa only [Algebra.smul_def, mul_comm] using he
  exact (Fintype.linearIndependent_iff.mp hb) (fun i => pairCoeff g w (x i)) hl j

end TwoGroupField

end

end SkewFields
