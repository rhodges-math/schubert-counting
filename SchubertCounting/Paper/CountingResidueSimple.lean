module

public import SchubertCounting.Paper.CountingResidueCount

/-! # Unique integral lifts of reduced special points -/

@[expose] public section

namespace Counting

open IsLocalRing RingTheory.Sequence

variable (k B : Type*) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
  [Module.Finite k B] [IsReduced B]

/-- A local factor of a reduced finite algebra over an algebraically closed field
has length one. -/
theorem finite_reduced_local_finrank (p : PrimeSpectrum B) :
    Module.finrank k (Localization.AtPrime p.asIdeal) = 1 := by
  let C := Localization.AtPrime p.asIdeal
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let f : B →ₐ[k] C := IsScalarTower.toAlgHom k B C
  let _ : Module.Finite k C := Module.Finite.of_surjective f.toLinearMap
    (IsArtinianRing.localization_surjective p.asIdeal.primeCompl C)
  let _ : IsArtinianRing C := IsArtinianRing.of_finite k C
  let _ : Field C := (IsArtinianRing.isField_of_isReduced_of_isLocalRing C).toField
  let e : k ≃ₐ[k] C := AlgEquiv.ofBijective (Algebra.ofId k C)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O

/-- Reduction is a bijection between integral points and the primes of a finite
reduced special fiber cut out by regular residual equations. -/
theorem regular_residue_reduction_bijective {A : Type*} [CommRing A] [Algebra O A]
    [Algebra.FinitePresentation O A] [Module.Flat O A]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (f : List A)
    (hReg : IsWeaklyRegular (A ⧸ specialFiberIdeal O A)
      (f.map (Ideal.Quotient.mk (specialFiberIdeal O A))))
    (hFin :
      let B := A ⧸ Ideal.ofList f
      let J := specialFiberIdeal O B
      let _ : Algebra κ (B ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      Module.Finite κ (B ⧸ J))
    (hRed : IsReduced ((A ⧸ Ideal.ofList f) ⧸ specialFiberIdeal O (A ⧸ Ideal.ofList f))) :
    Function.Bijective (integralPointReduction O (B := A ⧸ Ideal.ofList f)) := by
  let B := A ⧸ Ideal.ofList f
  let J := specialFiberIdeal O B
  let Q := B ⧸ J
  let _ : Algebra κ Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let _ : Module.Finite κ Q := hFin
  let _ : IsReduced Q := hRed
  let p (q : PrimeSpectrum Q) := q.asIdeal.comap (Ideal.Quotient.mk J)
  have hp (q : PrimeSpectrum Q) : J ≤ p q := by
    intro b hb
    change Ideal.Quotient.mk J b ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    exact q.asIdeal.zero_mem
  let _ (q : PrimeSpectrum Q) : Algebra.QuasiFiniteAt O (p q) :=
    quasiFiniteAt_of_finite_special O (p q) (hp q) hFin
  have hLocal (q : PrimeSpectrum Q) : RegularResidueEquations v f (p q) :=
    specialFiberRegular_localizes O ((p q).comap (Ideal.Quotient.mk (Ideal.ofList f))) f hReg
  have hLength (q : PrimeSpectrum Q) : specialFiberLengthAt O (p q) (hp q) = 1 := by
    let q' : PrimeSpectrum Q := ⟨specialFiberPrime O (p q), specialFiberPrime_isPrime O _ (hp q)⟩
    have hq : q' = q := PrimeSpectrum.ext
      (Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective q.asIdeal)
    let _ : q'.asIdeal.IsPrime := q'.isPrime
    change Module.finrank κ (Localization.AtPrime q'.asIdeal) = 1
    exact (congrArg
      (fun q : PrimeSpectrum Q => Module.finrank κ (Localization.AtPrime q.asIdeal)) hq).trans
      (finite_reduced_local_finrank κ Q q)
  let _ (q : PrimeSpectrum Q) : Unique (ResiduePoints O (p q)) :=
    uniqueResidueLiftOfSimple v f (p q) (hp q) (hLocal q) (hLength q)
  let e := (integralPointsEquivResidueFibers (B := B) O).trans
    (Equiv.sigmaUnique (PrimeSpectrum Q) fun q => ResiduePoints O (p q))
  exact e.bijective

end Counting
