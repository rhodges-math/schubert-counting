module

public import SchubertCounting.ReductiveGroups.Groups.Exponential.BorelRootExponentialConjug
public import SchubertCounting.ReductiveGroups.Groups.Unipotent.BorelRootUnipotentLieDecomp
public import SchubertCounting.ReductiveGroups.Groups.Characters.AffineGroupCharacterWeights

/-!
# Borel Root Torus Coordinates

The split torus acts on the Borel Ga-only exponential
coordinates through the original character-weight decomposition. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti

universe u
variable {K B ι : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] [Finite ι]

local notation "𝔤" => Derivation K B (Bialgebra.CounitAlgebra K B K)
local notation "M" => Multiplicative (ι →₀ ℤ)

/-- Original split-torus points preserve the tangent of the
Borel's Ga-only subgroup, via its proved nonidentity-character decomposition. -/
theorem borelRootUnipotentTangent_torus_ad_mem
    (I J : HopfIdeal K B) (hJI : J ≤ I)
    (hI : HopfIdeal.IsMaximalTorus K (CommHopfAlgCat.of K B) I)
    (hJ : HopfIdeal.IsBorel K (CommHopfAlgCat.of K B) J)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π)
    (hker : ∀ a : B, π a = 0 ↔ a ∈ I.toIdeal)
    (hB : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K B))
    (t : WithConv (MonoidAlgebra K M →ₐ[K] K))
    (d : (derivationCompLieHom (B := K)
      (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B)
        (borelRootUnipotentHopfIdeal J π hπ)).hom).range) :
    affineGroupAdjointRepresentation (BialgHom.mapDomain π t) d.val ∈
      (derivationCompLieHom (B := K)
        (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B)
          (borelRootUnipotentHopfIdeal J π hπ)).hom).range := by
  let U := (derivationCompLieHom (B := K)
    (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B)
      (borelRootUnipotentHopfIdeal J π hπ)).hom).range
  let S := (derivationCompLieHom (B := K)
    (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of K B) J).hom).range
  let N : Submodule K 𝔤 := ⨆ (α : M) (_ : α ≠ 1),
    S.toSubmodule ⊓ affineGroupCharacterWeightSpace π α
  have hdecomp : U.toSubmodule = N :=
    BorelRootUnipotentTangent.eq_character_sum I J hJI hI hJ π hπ hker hB
  have hpres : N ≤ U.toSubmodule.comap (affineGroupAdjointRepresentation
      (BialgHom.mapDomain π t)) := by
    refine iSup_le fun α => iSup_le fun hα => ?_
    intro v hv
    have hvU : v ∈ U := by
      have hvN : v ∈ N := (le_iSup₂_of_le α hα le_rfl :
        S.toSubmodule ⊓ affineGroupCharacterWeightSpace π α ≤ N) hv
      change v ∈ U.toSubmodule
      rw [hdecomp]
      exact hvN
    change affineGroupAdjointRepresentation (BialgHom.mapDomain π t) v ∈ U
    rw [AffineGroupAdjoint.eq_character_of_mem_weight π α t v hv.2]
    exact U.smul_mem _ hvU
  exact hpres (hdecomp ▸ d.property)

/-- The proved exponential bijection is equivariant under each
torus point, including in the inverse direction. -/
theorem BorelRootUnipotentExponentialEquiv.symm_torus_conjugate
    (I J : HopfIdeal K B) (hJI : J ≤ I)
    (hI : HopfIdeal.IsMaximalTorus K (CommHopfAlgCat.of K B) I)
    (hJ : HopfIdeal.IsBorel K (CommHopfAlgCat.of K B) J)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π)
    (hker : ∀ a : B, π a = 0 ↔ a ∈ I.toIdeal)
    (hB : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K B))
    (t : WithConv (MonoidAlgebra K M →ₐ[K] K))
    (u : CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B)
      (borelRootUnipotentHopfIdeal J π hπ) (CommAlgCat.of K K)) :
    ∃ hu : BialgHom.mapDomain π t * u.val * (BialgHom.mapDomain π t)⁻¹ ∈
        CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B)
          (borelRootUnipotentHopfIdeal J π hπ) (CommAlgCat.of K K),
      (borelRootUnipotentExponentialEquiv J hJ π hπ).symm
        ⟨BialgHom.mapDomain π t * u.val * (BialgHom.mapDomain π t)⁻¹, hu⟩ =
        ⟨affineGroupAdjointRepresentation (BialgHom.mapDomain π t)
          ((borelRootUnipotentExponentialEquiv J hJ π hπ).symm u).val,
          borelRootUnipotentTangent_torus_ad_mem I J hJI hI hJ π hπ hker hB t
            ((borelRootUnipotentExponentialEquiv J hJ π hπ).symm u)⟩ :=
  BorelRootUnipotentExponentialEquiv.symm_conjugate J hJ π hπ
    (BialgHom.mapDomain π t)
    (borelRootUnipotentTangent_torus_ad_mem I J hJI hI hJ π hπ hker hB t) u

end ReductiveGroups
