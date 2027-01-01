module

public import SchubertCounting.ReductiveGroups.Groups.Representatives.WeylRepAbstract
public import SchubertCounting.ReductiveGroups.Groups.Representatives.RankOneReflectTransport
public import SchubertCounting.ReductiveGroups.Groups.Representatives.RootRankOneConjugation
public import SchubertCounting.ReductiveGroups.Groups.Representatives.CharacterReflection

/-! # Character reflections form a Weyl representative system -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open TauCeti LieAlgebra LieAlgebra.IsKilling LieModule

universe u

variable {K B ι : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing B] [HopfAlgebra K B] [Algebra.FiniteType K B] [Finite ι]

local notation "𝔤" => Derivation K B (Bialgebra.CounitAlgebra K B K)
local notation "M" => Multiplicative (ι →₀ ℤ)

/-- The chosen reflection points, indexed by the roots of the center
quotient, form a Weyl representative system for the torus point subgroup
`T(K)`, with transport meaning that `Ad(g)` maps every root's character space
onto the character space of the permuted root. -/
theorem reductive_isWeylRepresentativeSystem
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
    IsWeylRepresentativeSystem P
      (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K B) I (CommAlgCat.of K K))
      (fun r => characterReflectionPoint I hI π hπ hker hB (E.symm r))
      (fun g σ => ∀ r, (affineGroupCharacterWeightSpace π (E.symm r).val).map
          ((affineGroupAdjointLieEquiv g).toLinearEquiv : 𝔤 →ₗ[K] 𝔤) =
        affineGroupCharacterWeightSpace π (E.symm (σ r)).val) := by
  intro _ _ _ _ _ H P E
  have hspec := characterSl2PairChoice_isRootSl2Pair I hI π hπ hker hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact (hspec (E.symm r)).rootReflectionPoint_mem_normalizer I hπ hker
  · intro r
    exact (hspec (E.symm r)).rootReflectionPoint_sq_mem_torusPoints I hπ hker
  · exact affineGroupAdjoint_transport_one
      (fun r => affineGroupCharacterWeightSpace π (E.symm r).val)
  · intro g h σ τ hg hh
    exact affineGroupAdjoint_transport_mul
      (fun r => affineGroupCharacterWeightSpace π (E.symm r).val) g h σ τ hg hh
  · intro r s
    have hE : ∀ x : (centerQuotientCartan H).root,
        ReductiveCharacterRoots.characterCenterQuotientRootEquiv I hI π hπ hker hB (E.symm x) = x :=
      fun x => E.apply_symm_apply x
    have h := (hspec (E.symm r)).rootReflectionPoint_characterSpace_map I hI π hπ hker hB
      (E.symm r) (E.symm s)
    simp only [hE] at h
    exact h
  · intro g σ hg hTr r
    have hαβ : ∀ d ∈ affineGroupCharacterWeightSpace π (E.symm r).val,
        affineGroupAdjointRepresentation g d ∈
          affineGroupCharacterWeightSpace π (E.symm (σ r)).val := by
      intro d hd
      rw [← hTr r]
      exact Submodule.mem_map_of_mem hd
    exact conj_rootReflectionPoint_mem_torus_mul I hI π hπ hker hB g
      (fun t ht => (Subgroup.mem_normalizer_iff.mp hg t).mp ht)
      (hspec (E.symm r)) (hspec (E.symm (σ r))) hαβ

end ReductiveGroups
