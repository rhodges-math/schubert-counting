module

public import SchubertCounting.Paper.CountingResiduePolynomialComparison

/-! # The localized polynomial special fiber -/

@[expose] public section

namespace Counting

open IsLocalRing MvPolynomial RingTheory.Sequence

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable {ι : Type*}

/-- Localizing a polynomial ring at the pullback of a residual prime and reducing
the coefficients agrees with localizing the residual polynomial ring. -/
theorem localizedPolynomialSpecialFiber_model
    (p : Ideal (MvPolynomial ι (ResidueField R))) [p.IsPrime] :
    let P := MvPolynomial ι R
    let q := p.comap (polynomialResidue R (ι := ι)).toRingHom
    let A := Localization.AtPrime q
    ∃ e : (A ⧸ specialFiberIdeal R A) ≃+* Localization.AtPrime p,
      ∀ f : P, e (Ideal.Quotient.mk _ (algebraMap P A f)) =
        algebraMap (MvPolynomial ι (ResidueField R)) (Localization.AtPrime p)
          (polynomialResidue R f) := by
  let P := MvPolynomial ι R
  let P₀ := MvPolynomial ι (ResidueField R)
  let J := specialFiberIdeal R P
  let e := polynomialSpecialFiberEquiv R (ι := ι)
  let q := p.comap (polynomialResidue R (ι := ι)).toRingHom
  let p' := p.comap e.toRingHom
  let A := Localization.AtPrime q
  let A₀ := Localization.AtPrime p
  let C := Localization.AtPrime p'
  have hJ : J.map (algebraMap P A) = specialFiberIdeal R A := by
    change ((maximalIdeal R).map (algebraMap R P)).map (algebraMap P A) =
      (maximalIdeal R).map (algebraMap R A)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let e₀ := Ideal.quotientEquivAlgOfEq R hJ.symm
  let e₁ : (A ⧸ J.map (algebraMap P A)) ≃+* C := (quotientAtPrimeEquiv J p').toRingEquiv
  have hPrime : p'.primeCompl.map e.toRingEquiv.toMonoidHom = p.primeCompl :=
    e.toRingEquiv.map_primeCompl_comap_eq p
  let e₂ := IsLocalization.ringEquivOfRingEquiv C A₀ e.toRingEquiv hPrime
  have h₁ (f : P) : e₁ (Ideal.Quotient.mk _ (algebraMap P A f)) =
      algebraMap (P ⧸ J) C (Ideal.Quotient.mk J f) :=
    (quotientAtPrimeEquiv J p').commutes (Ideal.Quotient.mk J f)
  refine ⟨e₀.toRingEquiv.trans (e₁.trans e₂), ?_⟩
  intro f
  change e₂ (e₁ (e₀ (Ideal.Quotient.mk _ (algebraMap P A f)))) = _
  rw [Ideal.quotientEquivAlgOfEq_mk, h₁]
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := C) (Q := A₀) hPrime (Ideal.Quotient.mk J f)

/-- The localized residual regularity test for polynomial equations can be checked
in the localized polynomial ring over the residue field. -/
theorem localized_polynomial_residue_regular
    (p : Ideal (MvPolynomial ι (ResidueField R))) [p.IsPrime] (f : List (MvPolynomial ι R))
    (h : IsWeaklyRegular (Localization.AtPrime p)
      ((f.map (polynomialResidue R)).map (algebraMap _ (Localization.AtPrime p)))) :
    let q := p.comap (polynomialResidue R (ι := ι)).toRingHom
    let A := Localization.AtPrime q
    let J := specialFiberIdeal R A
    IsWeaklyRegular (A ⧸ J) ((f.map (algebraMap _ A)).map (Ideal.Quotient.mk J)) := by
  let q := p.comap (polynomialResidue R (ι := ι)).toRingHom
  let A := Localization.AtPrime q
  let J := specialFiberIdeal R A
  obtain ⟨e, he⟩ := localizedPolynomialSpecialFiber_model R p
  change IsWeaklyRegular (A ⧸ J) ((f.map (algebraMap _ A)).map (Ideal.Quotient.mk J))
  apply (isWeaklyRegular_ringEquiv_iff e _).mpr
  simp only [List.map_map] at h ⊢
  exact (congrArg (fun g => IsWeaklyRegular (Localization.AtPrime p) (f.map g)) (funext he)).mpr h

end Counting
