module

public import SchubertCounting.SchubertPolynomials.Coinvariants.ArtinRemainder
public import SchubertCounting.SchubertPolynomials.Coinvariants.SymmetricFunctionals
public import SchubertCounting.SchubertPolynomials.Basis.Support

/-! # The symmetric ideal and supported Schubert coordinates

The Artin remainder and extraction duality identify the original symmetric
ideal with the joint kernel of all Schubert coordinates supported in the
finite interval. The characterization holds over every commutative ring.

## References

* I. G. Macdonald, *Notes on Schubert polynomials*, Chapter IV.
-/

@[expose] public section

namespace SchubertPolynomial

noncomputable section

open MvPolynomial FinitaryPerm
open scoped Classical

variable {R : Type*} [CommRing R]

/-- An Artin polynomial with zero supported Schubert coordinates is zero. -/
theorem artin_eq_zero_of_coordinates {n : ℕ} {p : MvPolynomial ℕ+ R}
    (hp : p ∈ artinSpan R n)
    (hc : ∀ w : FinitaryPerm ℕ+, IsSupported n w → schubertFunctional R w p = 0) :
    p = 0 := by
  apply (schubertBasis R).repr.injective
  ext w
  simp only [map_zero, zero_apply]
  by_cases hw : IsSupported n w
  · rw [schubertBasis_repr]
    exact hc w hw
  · exact schubert_repr_eq_zero hp w hw

end

end SchubertPolynomial
