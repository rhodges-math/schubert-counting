module

public import SchubertCounting.ReductiveGroups.Groups.Unipotent.BorelRootUnipotentExponential
public import SchubertCounting.ReductiveGroups.Groups.GaCoordinates.GaUnitPointDetectsMorphism
public import SchubertCounting.ReductiveGroups.Groups.Additive.GaAffineGroupCommutation

/-!
# Borel Root Exponential Laws

Injectivity and commutation of the exponential points in the
Borel's Ga-only subgroup. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti

universe u
variable {K B ι : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B]

local notation "M" => Multiplicative (ι →₀ ℤ)

/-- Distinct tangent vectors give distinct original group points. -/
theorem borelRootUnipotentExponential_injective
    (J : HopfIdeal K B) (hJ : HopfIdeal.IsBorel K (CommHopfAlgCat.of K B) J)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π) :
    Function.Injective (borelRootUnipotentExponential J hJ π hπ) := by
  intro d e h
  apply Subtype.ext
  have ht := gaAffineGroupTangent_eq_of_points_one_eq
    (borelRootUnipotentGa J hJ π hπ d.val d.property)
    (borelRootUnipotentGa J hJ π hπ e.val e.property) h
  simpa only [borelRootUnipotentGa_tangent] using ht

end ReductiveGroups
