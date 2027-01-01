module

public import SchubertCounting.Paper.CountingResidueLaurentFiber

/-! # Polynomial equation algebras under reduction of coefficients -/

@[expose] public section

namespace Counting

open IsLocalRing MvPolynomial

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable {ι : Type*}

/-- Coefficientwise reduction for multivariate polynomials. -/
noncomputable def polynomialResidue : MvPolynomial ι R →ₐ[R] MvPolynomial ι (ResidueField R) :=
  mapAlgHom (Algebra.ofId R (ResidueField R))

/-- Its kernel is the extension of the base maximal ideal. -/
theorem polynomialResidue_ker : RingHom.ker (polynomialResidue R (ι := ι)).toRingHom =
    specialFiberIdeal R (MvPolynomial ι R) := by
  classical
  let P := MvPolynomial ι R
  let φ := polynomialResidue R (ι := ι)
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · intro p hp
    have hp0 : φ p = 0 := hp
    have hCoeff (a : ι →₀ ℕ) : residue R (p.coeff a) = 0 := by
      have h := congrArg (fun q : MvPolynomial ι (ResidueField R) => q.coeff a) hp0
      change ((MvPolynomial.map (residue R) p).coeff a) =
        (0 : MvPolynomial ι (ResidueField R)).coeff a at h
      rw [coeff_map] at h
      exact h
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [show monomial i (p.coeff i) = monomial i 1 * C (p.coeff i) by
      rw [mul_comm, C_mul_monomial, mul_one]]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (algebraMap R P)
      ((residue_eq_zero_iff _).mp (hCoeff i)))
  · intro r hr
    change φ (algebraMap R P r) = 0
    rw [φ.commutes, IsScalarTower.algebraMap_apply R (ResidueField R) _]
    change algebraMap (ResidueField R) (MvPolynomial ι (ResidueField R)) (residue R r) = 0
    rw [(residue_eq_zero_iff r).mpr hr, map_zero]

/-- The special fiber of a polynomial algebra is the polynomial algebra over the
residue field. -/
noncomputable def polynomialSpecialFiberEquiv :
    (MvPolynomial ι R ⧸ specialFiberIdeal R (MvPolynomial ι R)) ≃ₐ[R]
      MvPolynomial ι (ResidueField R) :=
  (Ideal.quotientEquivAlgOfEq R (polynomialResidue_ker R).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := polynomialResidue R)
      (MvPolynomial.map_surjective (residue R) residue_surjective))

/-- Reduction commutes with imposing a finite list of polynomial equations. -/
noncomputable def polynomialSystemSpecialEquiv (f : List (MvPolynomial ι R)) :
    let B := MvPolynomial ι R ⧸ Ideal.ofList f
    (B ⧸ specialFiberIdeal R B) ≃ₐ[R]
      (MvPolynomial ι (ResidueField R) ⧸ Ideal.ofList (f.map (polynomialResidue R))) := by
  let P := MvPolynomial ι R
  let I := Ideal.ofList f
  let J := specialFiberIdeal R P
  let B := P ⧸ I
  let N := specialFiberIdeal R B
  have hN : N = J.map (Ideal.Quotient.mk I) := by
    change (maximalIdeal R).map (algebraMap R B) =
      ((maximalIdeal R).map (algebraMap R P)).map (Ideal.Quotient.mk I)
    rw [Ideal.map_map]
    rfl
  let e₀ := Ideal.quotientEquivAlgOfEq R hN
  let e₁ := DoubleQuot.quotQuotEquivCommₐ R I J
  let e := polynomialSpecialFiberEquiv R (ι := ι)
  have he : Ideal.ofList (f.map (polynomialResidue R)) =
      (I.map (Ideal.Quotient.mk J)).map e.toRingHom := by
    change Ideal.ofList _ = ((Ideal.ofList f).map (Ideal.Quotient.mk J)).map e.toRingHom
    rw [Ideal.map_ofList, Ideal.map_ofList, List.map_map]
    rfl
  exact e₀.trans (e₁.trans (Ideal.quotientEquivAlg (I.map (Ideal.Quotient.mk J))
    (Ideal.ofList (f.map (polynomialResidue R))) e he))

/-- Reducing the class of a polynomial reduces its coefficients before taking its class
in the residual equation algebra. -/
theorem polynomialSystemSpecialEquiv_mk (f : List (MvPolynomial ι R)) (p : MvPolynomial ι R) :
    polynomialSystemSpecialEquiv R f (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (polynomialResidue R p) := rfl

end Counting
