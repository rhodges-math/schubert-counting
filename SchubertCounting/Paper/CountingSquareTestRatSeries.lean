module

public import SchubertCounting.Paper.CountingUniversalTupleFractionMaps
public import SchubertCounting.Paper.CountingRankLatBasic

/-! # The rational function division ring inside the Laurent series

For a division ring `D` and a central indeterminate `z`, the rational function division ring
`D(z)` is `Frac D Unit`, the division ring of fractions of the polynomials in one central
variable. Expanding at `z = 0` embeds it into the Laurent series `D((z)) = Laur D`
(`sqSeries`), sending `z` to the uniformizer (`sqSeries_var`), constants to constants
(`sqSeries_const`), and commuting with every coefficient homomorphism extended by fixing `z`
(`sqSeries_mapCoeffs`). The `z`-adic valuation `ord_z` of `D(z)` is the order of this expansion.
Ranks, nullities and invertibility of matrices over `D(z)` agree with those of their images.
-/

@[expose] public section

namespace Counting

open CentralMultivar GaussSeries Matrix SkewFields

noncomputable section

/-- The division ring structure of `D(z)`. -/
@[instance_reducible] def sqFracDivisionRing (D : Type*) [DivisionRing D] :
    DivisionRing (Frac D Unit) := inferInstance

attribute [local instance] sqFracDivisionRing

variable {D : Type*} [DivisionRing D]

/-- The exponent of a monomial in one variable. -/
def sqExponent : (Unit →₀ ℕ) →+ ℤ :=
  (Nat.castAddMonoidHom ℤ).comp (FunLike.evalAddMonoidHom (Unit →₀ ℕ) ())

/-- A monomial in one variable is determined by its exponent. -/
theorem sqExponent_injective : Function.Injective sqExponent := by
  intro e f h
  have h' : ((e () : ℕ) : ℤ) = f () := h
  exact Finsupp.ext fun u => by cases u; exact_mod_cast h'

/-- The central indeterminate `z` of `D(z)`. -/
def sqVar : Frac D Unit := ofPoly (AddMonoidAlgebra.single (Finsupp.single () 1) 1)

/-- The expansion `D(z) → D((z))` at `z = 0`. -/
def sqSeries : Frac D Unit →+* Laur D :=
  lift (centralMonoidAlgebraSeries (D := D) sqExponent) fun _ hp => isUnit_iff_ne_zero.2
    ((map_ne_zero_iff _ (centralPolynomial_injective _ sqExponent_injective)).2 hp)

/-- On polynomials the expansion is the series of the polynomial. -/
theorem sqSeries_ofPoly (p : Polys D Unit) :
    sqSeries (ofPoly p) = centralMonoidAlgebraSeries sqExponent p :=
  lift_ofPoly _ _ _

/-- The expansion sends `z` to the uniformizer. -/
theorem sqSeries_var : sqSeries (sqVar : Frac D Unit) = piPow 1 := by
  rw [sqVar, sqSeries_ofPoly, centralMonoidAlgebraSeries_single]
  simp [sqExponent, piPow, FunLike.evalAddMonoidHom_apply]

/-- The expansion sends constants to constants. -/
theorem sqSeries_const (d : D) : sqSeries (foldedFractionConst (ι := Unit) d) = MNSeries.C d := by
  change sqSeries (ofPoly (AddMonoidAlgebra.single 0 d)) = _
  rw [sqSeries_ofPoly, centralMonoidAlgebraSeries_single, MNSeries.C_apply]
  simp

/-- The expansion is injective. -/
theorem sqSeries_injective : Function.Injective (sqSeries : Frac D Unit → Laur D) :=
  sqSeries.injective

/-- Coefficient homomorphisms act on a single term coefficientwise. -/
theorem mapL_single (φ : D →+* D) (g : Multiplicative ℤ) (b : D) :
    mapL φ (MNSeries.single g b) = MNSeries.single g (φ b) := by
  apply MNSeries.coeff_injective
  funext a
  change φ ((MNSeries.single g b).coeff a) = (MNSeries.single g (φ b)).coeff a
  rw [MNSeries.coeff_single, MNSeries.coeff_single, apply_ite φ, map_zero]

/-- The expansion commutes with a coefficient homomorphism that fixes `z`. -/
theorem sqSeries_mapCoeffs (φ : D →+* D) (x : Frac D Unit) :
    sqSeries (mapCoeffs φ x) = mapL φ (sqSeries x) := by
  have h := foldedFraction_hom_ext (sqSeries.comp (mapCoeffs φ)) ((mapL φ).comp sqSeries)
    (fun p => by
      simp only [RingHom.comp_apply, mapCoeffs_ofPoly, sqSeries_ofPoly]
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single e b =>
        rw [AddMonoidAlgebra.mapRingHom_single, centralMonoidAlgebraSeries_single,
          centralMonoidAlgebraSeries_single, mapL_single])
  exact congrFun (congrArg DFunLike.coe h) x

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

omit [DecidableEq n] [Fintype m] in
/-- The kernel dimension over `D(z)` equals that over `D((z))`. -/
theorem sqSeries_rightNullity (B : Matrix m n (Frac D Unit)) :
    rightNullity (B.map sqSeries) = rightNullity B :=
  rightNullity_map_ringHom sqSeries B

end

end Counting
