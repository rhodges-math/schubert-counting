module

public import SchubertCounting.GroupActions.Varieties.CoordinateCharts
public import SchubertCounting.GroupActions.Varieties.OpenPoints

/-! # Rational points of the punctured additive group

The canonical additive parameter evaluates the generator of the symmetric algebra.
Its nonvanishing therefore describes the rational image of the punctured additive group.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
namespace GroupActions
noncomputable section
universe u
variable (K : Type u) [Field K]

/-- A affine point belongs to a principal open exactly when its coordinate is nonzero. -/
theorem affineBasic_mem {A : Type u} [CommRing A] [Algebra K A]
    [IsReduced A] [Algebra.FiniteType K A] (a : A) (x : (affineVariety K A).points) :
    (affineVariety K A).pointMap x ∈ PrimeSpectrum.basicOpen a ↔
      affineVarietyPointsEquiv K A x a ≠ 0 := by
  obtain ⟨p, rfl⟩ := affinePointsEquiv.surjective x
  rw [show (affineVariety K A).pointMap (affinePointsEquiv p) =
      (⟨RingHom.ker (RingHomClass.toRingHom p), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) from
        affinePointsEquiv_prime p]
  change p a ≠ 0 ↔ (affinePointsEquiv.symm (affinePointsEquiv p)) a ≠ 0
  rw [Equiv.symm_apply_apply]

/-- Membership in the punctured additive open is nonvanishing of the canonical parameter. -/
theorem mem_additiveNonzero (x : (additiveVariety K).points) :
    (additiveVariety K).pointMap x ∈ additiveNonzero K ↔
      (additivePointsEquiv K).symm x ≠ 0 := by
  exact (affineBasic_mem K (SymmetricAlgebra.ι K K 1) x).trans
    (by rw [additive_eval_generator K x])

/-- The punctured additive inclusion has exactly the points with nonzero parameter. -/
theorem additiveNonzero_points [IsAlgClosed K] :
    Set.range (Variety.mapPoints ((additiveVariety K).openInclusion (additiveNonzero K))) =
      {x | (additivePointsEquiv K).symm x ≠ 0} := by
  rw [Variety.range_mapPoints, Variety.openInclusion_range]
  ext x
  exact mem_additiveNonzero K x

end
end GroupActions
