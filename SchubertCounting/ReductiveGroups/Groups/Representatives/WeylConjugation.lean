module

public import SchubertCounting.ReductiveGroups.Groups.Representatives.WeylRepReflections

/-! # Weyl representatives and conjugation of root subgroups -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti LieAlgebra LieAlgebra.IsKilling LieModule

universe u
variable {K B ι : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] [Finite ι]

local notation "𝔤" => Derivation K B (Bialgebra.CounitAlgebra K B K)
local notation "M" => Multiplicative (ι →₀ ℤ)

/-- The representative `ẇ` of a Weyl element `w` of the center-quotient
root system: the product of the chosen root reflection points along the chosen
reduced word of `w` for the base `b`. -/
def weylRepresentative
    (I : HopfIdeal K B)
    (hI : HopfIdeal.IsMaximalTorus K (CommHopfAlgCat.of K B) I)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π)
    (hker : ∀ a : B, π a = 0 ↔ a ∈ I.toIdeal)
    (hB : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K B)) :
    let _ := finiteTypeAffineGroup_tangent_finite (K := K) (B := B)
    let _ := reductive_tangent_hasCentralRadical hB
    let _ := ReductiveTorusRootSystem.tangent_centerQuotient_isKilling hB
    let _ := MaximalTorusLieCartan.maximalTorus_coordinateTangent_isCartan I hI π hπ hker hB
    let _ := ReductiveTorusRootSystem.coordinateCenterQuotient_isCartan I hI π hπ hker hB
    let P := rootSystem (centerQuotientCartan (diagonalizableTangentImage π))
    P.Base → P.weylGroup → WithConv (B →ₐ[K] K) := by
  intro _ _ _ _ _ P b w
  exact weylElementPoint (fun r => characterReflectionPoint I hI π hπ hker hB
    ((ReductiveCharacterRoots.characterCenterQuotientRootEquiv I hI π hπ hker hB).symm r)) b w

/-- `ẇ` normalizes the torus points `T(K)`. -/
theorem weylRepresentative_mem_normalizer
    (I : HopfIdeal K B)
    (hI : HopfIdeal.IsMaximalTorus K (CommHopfAlgCat.of K B) I)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π)
    (hker : ∀ a : B, π a = 0 ↔ a ∈ I.toIdeal)
    (hB : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K B)) :
    let _ := finiteTypeAffineGroup_tangent_finite (K := K) (B := B)
    let _ := reductive_tangent_hasCentralRadical hB
    let _ := ReductiveTorusRootSystem.tangent_centerQuotient_isKilling hB
    let _ := MaximalTorusLieCartan.maximalTorus_coordinateTangent_isCartan I hI π hπ hker hB
    let _ := ReductiveTorusRootSystem.coordinateCenterQuotient_isCartan I hI π hπ hker hB
    let H := diagonalizableTangentImage π
    let P := rootSystem (centerQuotientCartan H)
    ∀ (b : P.Base) (w : P.weylGroup),
      weylRepresentative I hI π hπ hker hB b w ∈ Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B) I (CommAlgCat.of K K) :
          Set (WithConv (B →ₐ[K] K))) := by
  intro _ _ _ _ _ H P
  let E := ReductiveCharacterRoots.characterCenterQuotientRootEquiv I hI π hπ hker hB
  let n := fun r : (centerQuotientCartan H).root =>
    characterReflectionPoint I hI π hπ hker hB (E.symm r)
  have hsys : IsWeylRepresentativeSystem P
      (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B) I (CommAlgCat.of K K)) n
      (fun g σ => ∀ r, (affineGroupCharacterWeightSpace π (E.symm r).val).map
          ((affineGroupAdjointLieEquiv g).toLinearEquiv : 𝔤 →ₗ[K] 𝔤) =
        affineGroupCharacterWeightSpace π (E.symm (σ r)).val) :=
    reductive_isWeylRepresentativeSystem I hI π hπ hker hB
  intro b w
  exact hsys.weylElementPoint_mem_normalizer b w

/-- **`ẇ` acts by `w` on root spaces.** `Ad(ẇ)` maps the character space of
every root `r` onto the character space of the root `w(r)`
(`weylGroupToPerm w r`). -/
theorem weylRepresentative_characterSpace_map
    (I : HopfIdeal K B)
    (hI : HopfIdeal.IsMaximalTorus K (CommHopfAlgCat.of K B) I)
    (π : B →ₐc[K] MonoidAlgebra K M) (hπ : Function.Surjective π)
    (hker : ∀ a : B, π a = 0 ↔ a ∈ I.toIdeal)
    (hB : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K B)) :
    let _ := finiteTypeAffineGroup_tangent_finite (K := K) (B := B)
    let _ := reductive_tangent_hasCentralRadical hB
    let _ := ReductiveTorusRootSystem.tangent_centerQuotient_isKilling hB
    let _ := MaximalTorusLieCartan.maximalTorus_coordinateTangent_isCartan I hI π hπ hker hB
    let _ := ReductiveTorusRootSystem.coordinateCenterQuotient_isCartan I hI π hπ hker hB
    let H := diagonalizableTangentImage π
    let P := rootSystem (centerQuotientCartan H)
    let E := ReductiveCharacterRoots.characterCenterQuotientRootEquiv I hI π hπ hker hB
    ∀ (b : P.Base) (w : P.weylGroup) (r : (centerQuotientCartan H).root),
      (affineGroupCharacterWeightSpace π (E.symm r).val).map
          ((affineGroupAdjointLieEquiv (weylRepresentative I hI π hπ hker hB b w)).toLinearEquiv :
            𝔤 →ₗ[K] 𝔤) =
        affineGroupCharacterWeightSpace π (E.symm (P.weylGroupToPerm w r)).val := by
  intro _ _ _ _ _ H P E
  let n := fun r : (centerQuotientCartan H).root =>
    characterReflectionPoint I hI π hπ hker hB (E.symm r)
  have hsys : IsWeylRepresentativeSystem P
      (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B) I (CommAlgCat.of K K)) n
      (fun g σ => ∀ r, (affineGroupCharacterWeightSpace π (E.symm r).val).map
          ((affineGroupAdjointLieEquiv g).toLinearEquiv : 𝔤 →ₗ[K] 𝔤) =
        affineGroupCharacterWeightSpace π (E.symm (σ r)).val) :=
    reductive_isWeylRepresentativeSystem I hI π hπ hker hB
  intro b w r
  exact hsys.weylElementPoint_transport b w r

end ReductiveGroups
