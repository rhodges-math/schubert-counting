module

public import SchubertCounting.Paper.CountingSpanGenericValuation
public import SchubertCounting.SeriesFields.ValueIndependence
public import SchubertCounting.SeriesFields.Tower

/-! # Lexicographic realization of the geometric generic target -/

@[expose] public section

namespace Counting

open MvPolynomial SeriesFields

variable {n b : ℕ}

/-- Independent lexicographic values realize the generic target variables as
monomials in the iterated Puiseux field. -/
theorem exists_genericTargetLexEmbedding (ω : LowerPos n → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) :
    ∃ ψ : GenericTargetClosure n →+* IterPuiseux b,
      ∀ p : MvPolynomial (LowerPos n) ℂ,
        ψ (genericTargetPolynomialMap n p) =
          MvPolynomial.aeval (fun e => IterPuiseux.monomial b (ω e)) p := by
  let t (e : LowerPos n) := IterPuiseux.monomial b (ω e)
  have ht (e : LowerPos n) : t e ≠ 0 := IterPuiseux.monomial_ne_zero b _
  have hv : (fun e => IterPuiseux.valVec b (t e)) = ω := by
    funext e
    exact IterPuiseux.valVec_monomial b _
  have hAlg : AlgebraicIndependent ℂ t :=
    IterPuiseux.algebraicIndependent_of_valVec b t ht (hv.symm ▸ hω)
  let ψ₀ : MvPolynomial (LowerPos n) ℂ →+* IterPuiseux b := (MvPolynomial.aeval t).toRingHom
  let ψ₁ : GenericTargetField n →+* IterPuiseux b := IsFractionRing.lift (g := ψ₀) hAlg
  let : Algebra (GenericTargetField n) (IterPuiseux b) := ψ₁.toAlgebra
  let ψ : GenericTargetClosure n →ₐ[GenericTargetField n] IterPuiseux b := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, fun p => ?_⟩
  change ψ (algebraMap (GenericTargetField n) (GenericTargetClosure n)
    (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n) p)) = ψ₀ p
  rw [AlgHom.commutes]
  change ψ₁ (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n) p) = ψ₀ p
  exact IsFractionRing.lift_algebraMap hAlg p

/-- The valuation induced by the lexicographic realization of the target. -/
noncomputable def geometricGenericLexValuation (ω : LowerPos n → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) :
    AddValuation (GenericTargetClosure n) (WithTop (Lex (Fin b → ℚ))) :=
  (IterPuiseux.val b).comap (exists_genericTargetLexEmbedding ω hω).choose

end Counting
