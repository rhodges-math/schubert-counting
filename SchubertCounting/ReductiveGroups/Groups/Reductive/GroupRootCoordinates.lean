module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupPinnedRootMaps
public import Mathlib.LinearAlgebra.Basis.SMul
public import SchubertCounting.ReductiveGroups.Groups.RootCoordinates.BorelRootProductChartInv
public import SchubertCounting.ReductiveGroups.Groups.RootCoordinates.ProductPolynomialEquiv
public import SchubertCounting.ReductiveGroups.Groups.RootCoordinates.RootSubsetCoordinates
public import SchubertCounting.ReductiveGroups.Groups.RootCoordinates.BorelRootCoordinateBasis
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootSets

/-!
# Coordinate algebras of closed positive-root subgroups

A single choice of Borel root maps and tangent basis gives closed subgroups
for integrally closed positive-root sets. Their coordinate algebras are polynomial
algebras indexed by the positive roots in the specified support.
-/

@[expose] public section

noncomputable section
namespace ReductiveGroups.ReductiveGroupData
open TauCeti
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (G : ReductiveGroupData K)

/-- The involution in a Chevalley system pinned by the fixed simple parameters. -/
def pinnedRootInvolution : G.centerQuotient ≃ₗ⁅K⁆ G.centerQuotient :=
  Classical.choose G.exists_pinnedRootParameters

/-- Chevalley root vectors compatible with both fixed simple-root parameters. -/
def pinnedRootVectors : LieModule.Weight K G.cartan G.centerQuotient → G.centerQuotient :=
  Classical.choose (Classical.choose_spec G.exists_pinnedRootParameters)

/-- Additive root parameters realizing the pinned Chevalley vectors. -/
def pinnedRootMaps : G.rootIndex → G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec G.exists_pinnedRootParameters))

private theorem pinnedSpec : G.IsPinnedRootParameters G.pinnedRootInvolution
    G.pinnedRootVectors G.pinnedRootMaps := Classical.choose_spec (Classical.choose_spec
  (Classical.choose_spec G.exists_pinnedRootParameters))

/-- The chosen root vectors form a Chevalley system. -/
theorem pinnedRootVectors_chevalley :
    IsChevalleySystem G.pinnedRootInvolution G.pinnedRootVectors :=
  (pinnedSpec G).1

/-- The pinned root parameters have their original root weights. -/
theorem pinnedRootMaps_weight (r : G.rootIndex) :
    gaAffineGroupTangent (G.pinnedRootMaps r) ∈ G.rootWeightSpace r :=
  ((pinnedSpec G).2.1 r).1

/-- The pinned parameter tangents map to the chosen Chevalley vectors. -/
theorem pinnedRootMaps_quotient (r : G.rootIndex) :
    centerQuotientLieHom (K := K) (gaAffineGroupTangent (G.pinnedRootMaps r)) =
      G.pinnedRootVectors r.val :=
  ((pinnedSpec G).2.1 r).2.1

/-- Every pinned root tangent is nonzero. -/
theorem pinnedRootMaps_ne_zero (r : G.rootIndex) :
    gaAffineGroupTangent (G.pinnedRootMaps r) ≠ 0 := by
  intro hz
  have h := G.pinnedRootMaps_quotient r
  rw [hz, map_zero] at h
  exact G.pinnedRootVectors_chevalley.toIsSl2System.ne_zero r.val
    (LieSubalgebra.isNonZero_coe_root r) h.symm

/-- The positive pinned simple parameter is the fixed rank-one parameter. -/
@[simp] theorem pinnedRootMaps_simple (i : G.rootBase.support) :
    G.pinnedRootMaps i.val = G.simpleRootMap i :=
  ((pinnedSpec G).2.2 i).1

/-- The negative pinned simple parameter is the fixed rank-one partner. -/
@[simp] theorem pinnedRootMaps_negative (i : G.rootBase.support) :
    G.pinnedRootMaps (-i.val) = G.negativeSimpleRootMap i :=
  ((pinnedSpec G).2.2 i).2

private theorem borelCharacter_root (i : borelRootCharacterIndex G.borelIdeal G.torusSplit) :
    G.rootCharacter (G.borelCharacterRootEquiv i).val = i.val := by
  change (G.characterRootEquiv.symm (G.characterRootEquiv
    (borelRootCharacterOccurring G.borelIdeal G.torusSplit i))).val = i.val
  rw [Equiv.symm_apply_apply]
  rfl

/-- Pinned additive root subgroups realizing the positive Borel root spaces. -/
def borelRootMaps : borelRootCharacterIndex G.borelIdeal G.torusSplit →
    G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K :=
  fun i => G.pinnedRootMaps (G.borelCharacterRootEquiv i).val

/-- Each chosen additive subgroup tangent has its indexing torus character. -/
theorem borelRootMaps_weight (i : borelRootCharacterIndex G.borelIdeal G.torusSplit) :
    gaAffineGroupTangent (G.borelRootMaps i) ∈
      affineGroupCharacterWeightSpace G.torusSplit i.val := by
  have h := G.pinnedRootMaps_weight (G.borelCharacterRootEquiv i).val
  change _ ∈ affineGroupCharacterWeightSpace G.torusSplit
    (G.rootCharacter (G.borelCharacterRootEquiv i).val) at h
  simpa only [borelRootMaps, G.borelCharacter_root i] using h

/-- The unipotent tangent has a basis, indexed by Borel root characters, formed by the tangents
of the chosen root subgroup maps. -/
theorem basis_exists :
    ∃ e : Module.Basis (borelRootCharacterIndex G.borelIdeal G.torusSplit) K
        G.unipotentTangent,
      ∀ i, (e i).val = gaAffineGroupTangent (G.borelRootMaps i) := by
  obtain ⟨x, e, he, hw, _⟩ := exists_borelRootCoordinateBasis G.torusIdeal G.borelIdeal
    G.borel_le_torus G.isMaximalTorus G.isBorel G.torusSplit G.split_surjective
    G.split_eq_zero G.reductive
  have scale (i : borelRootCharacterIndex G.borelIdeal G.torusSplit) :
      ∃ c : Kˣ, (c : K) • (e i).val = gaAffineGroupTangent (G.borelRootMaps i) := by
    let r := (G.borelCharacterRootEquiv i).val
    have ho : (e i).val ∈ G.rootWeightSpace r := by
      change _ ∈ affineGroupCharacterWeightSpace G.torusSplit (G.rootCharacter r)
      rw [G.borelCharacter_root i, he i]
      exact hw i
    have hn : gaAffineGroupTangent (G.borelRootMaps i) ∈ G.rootWeightSpace r :=
      G.pinnedRootMaps_weight r
    have he0 : (⟨(e i).val, ho⟩ : G.rootWeightSpace r) ≠ 0 := by
      intro hz
      have he0 : (e i).val = 0 :=
        congrArg (fun v : G.rootWeightSpace r => (v : G.tangent)) hz
      exact e.ne_zero i (Subtype.ext he0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ he0).mp
      (G.rootWeightSpace_finrank r) (⟨gaAffineGroupTangent (G.borelRootMaps i), hn⟩ :
        G.rootWeightSpace r)
    have hc0 : c ≠ 0 := by
      intro hz
      have h := congrArg Subtype.val hc
      rw [hz, zero_smul] at h
      exact G.pinnedRootMaps_ne_zero r h.symm
    exact ⟨Units.mk0 c hc0, congrArg Subtype.val hc⟩
  choose c hc using scale
  refine ⟨e.unitsSMul c, ?_⟩
  intro i
  change ((e.unitsSMul c) i).val = _
  rw [Module.Basis.unitsSMul_apply]
  exact hc i

/-- The chosen basis of the unipotent tangent, indexed by Borel root characters. -/
def borelRootBasis : Module.Basis (borelRootCharacterIndex G.borelIdeal G.torusSplit) K
    G.unipotentTangent := Classical.choose G.basis_exists

/-- The chosen basis vectors are the tangents of the chosen root subgroup maps. -/
theorem borelRootBasis_tangent (i : borelRootCharacterIndex G.borelIdeal G.torusSplit) :
    (G.borelRootBasis i).val = gaAffineGroupTangent (G.borelRootMaps i) :=
  Classical.choose_spec G.basis_exists i

/-- The Hopf ideal of the subgroup supported on a closed positive-root subset. -/
def rootSubsetIdeal (R : Set G.rootIndex) (hR : IsPositiveRootClosed G.rootBase R) :
    HopfIdeal K G.coordinateAlgebra :=
  BorelRootSubset.ideal G.torusIdeal G.borelIdeal G.borel_le_torus G.isMaximalTorus
    G.isBorel G.torusSplit G.split_surjective G.split_eq_zero G.reductive G.borelRootMaps
    G.borelRootBasis G.borelRootBasis_tangent G.borelRootMaps_weight
    (G.rootCharacters R) (G.rootCharacters_closed R hR)

/-- The finite type coordinate Hopf algebra of a closed positive-root subgroup. -/
def rootSubsetAlgebra (R : Set G.rootIndex) (hR : IsPositiveRootClosed G.rootBase R) :
    FiniteTypeCommHopfAlgCat.{u, u} K :=
  FiniteTypeCommHopfAlgCat.quotient G.coordinateAlgebra (G.rootSubsetIdeal R hR)

/-- Root-support coordinate indices correspond to the positive roots in the specified set. -/
def rootSubsetIndexEquiv (R : Set G.rootIndex) :
    G.rootCharacters R ≃ {r : G.rootIndex // G.rootBase.IsPos r ∧ r ∈ R} :=
  (G.borelCharacterRootEquiv.subtypeEquiv (q := fun r => r.val ∈ R)
    (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => G.rootBase.IsPos r) (fun r => r ∈ R))

/-- A fixed ordering of all coordinate roots in the specified support. -/
def rootSubsetOrder (R : Set G.rootIndex) : List (G.rootCharacters R) := by
  classical
  let _ := finite_borelRootCharacterIndex G.borelIdeal G.torusSplit G.split_surjective
  let _ : Fintype (G.rootCharacters R) := Fintype.ofFinite _
  exact Finset.univ.toList

/-- The fixed ordering of the coordinate roots in the support has no repetitions. -/
theorem rootSubsetOrder_nodup (R : Set G.rootIndex) : (G.rootSubsetOrder R).Nodup := by
  classical
  simp only [rootSubsetOrder, Finset.nodup_toList]

/-- Every coordinate root in the support occurs in the fixed ordering. -/
theorem rootSubsetOrder_complete (R : Set G.rootIndex) (i : G.rootCharacters R) :
    i ∈ G.rootSubsetOrder R := by
  classical
  simp only [rootSubsetOrder, Finset.mem_toList, Finset.mem_univ]

/-- Ordered additive root multiplication gives polynomial coordinates on a closed root subgroup. -/
def rootSubsetCoordinateEquiv (R : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R) :
    G.rootSubsetAlgebra R hR ≃ₐ[K]
      MvPolynomial {r : G.rootIndex // G.rootBase.IsPos r ∧ r ∈ R} K :=
  (BorelRootSubset.coordinateEquiv G.torusIdeal G.borelIdeal G.borel_le_torus G.isMaximalTorus
    G.isBorel G.torusSplit G.split_surjective G.split_eq_zero G.reductive G.borelRootMaps
    G.borelRootBasis G.borelRootBasis_tangent G.borelRootMaps_weight (G.rootCharacters R)
    (G.rootCharacters_closed R hR) (G.rootSubsetOrder R) (G.rootSubsetOrder_nodup R)
    (G.rootSubsetOrder_complete R)).trans
      (MvPolynomial.renameEquiv K (G.rootSubsetIndexEquiv R))

/-- The coordinate algebra of a closed positive-root subgroup is a domain. -/
instance rootSubsetAlgebra_isDomain (R : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R) : IsDomain (G.rootSubsetAlgebra R hR) :=
  (G.rootSubsetCoordinateEquiv R hR).injective.isDomain
    (G.rootSubsetCoordinateEquiv R hR).toRingHom

/-- The defining ideal of the full unipotent subgroup is contained in every root-support ideal. -/
theorem unipotentIdeal_le_rootSubset (R : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R) : G.unipotentIdeal ≤ G.rootSubsetIdeal R hR :=
  BorelRootSubset.unipotentIdeal_le G.torusIdeal G.borelIdeal G.borel_le_torus
    G.isMaximalTorus G.isBorel G.torusSplit G.split_surjective G.split_eq_zero G.reductive
    G.borelRootMaps G.borelRootBasis G.borelRootBasis_tangent G.borelRootMaps_weight
    (G.rootCharacters R) (G.rootCharacters_closed R hR)

/-- The group of rational points of a closed positive-root subgroup. -/
def rootSubsetPoints (R : Set G.rootIndex) (hR : IsPositiveRootClosed G.rootBase R) :
    Subgroup G.points :=
  CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of K G.coordinateAlgebra)
    (G.rootSubsetIdeal R hR) (CommAlgCat.of K K)

/-- Every closed positive-root subgroup lies in the chosen unipotent subgroup. -/
theorem rootSubsetPoints_le_unipotent (R : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R) : G.rootSubsetPoints R hR ≤ G.unipotentPoints :=
  CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ (G.unipotentIdeal_le_rootSubset R hR) _

/-- Rational points of a root-support subgroup are precisely the supported logarithm points. -/
theorem rootSubsetPoints_eq (R : Set G.rootIndex) (hR : IsPositiveRootClosed G.rootBase R) :
    G.rootSubsetPoints R hR =
      (borelRootSubsetSubgroup G.torusIdeal G.borelIdeal G.borel_le_torus G.isMaximalTorus
        G.isBorel G.torusSplit G.split_surjective G.split_eq_zero G.reductive G.borelRootMaps
        G.borelRootBasis G.borelRootBasis_tangent G.borelRootMaps_weight (G.rootCharacters R)
        (G.rootCharacters_closed R hR)).map G.unipotentPoints.subtype :=
  BorelRootSubset.points_ideal G.torusIdeal G.borelIdeal G.borel_le_torus G.isMaximalTorus
    G.isBorel G.torusSplit G.split_surjective G.split_eq_zero G.reductive G.borelRootMaps
    G.borelRootBasis G.borelRootBasis_tangent G.borelRootMaps_weight
    (G.rootCharacters R) (G.rootCharacters_closed R hR)

end ReductiveGroups.ReductiveGroupData
