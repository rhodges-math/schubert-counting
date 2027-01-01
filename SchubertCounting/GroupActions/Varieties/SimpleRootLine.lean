module

public import SchubertCounting.GroupActions.Varieties.RootLine
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupSimpleRoots
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootTangent
public import SchubertCounting.ReductiveGroups.Roots.Inversions.PositiveRootClosedSets

/-! # The specified additive coordinate on a simple root subgroup -/

@[expose] public section

open CategoryTheory AlgebraicGeometry ReductiveGroups TauCeti
namespace SchubertGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroupData K) (i : G.rootBase.support)

/-- The singleton of a simple root is a closed set of positive roots. -/
theorem simpleClosed : IsPositiveRootClosed G.rootBase {(i : G.rootIndex)} := by
  rw [← leftRootInversionIndices_simple G.rootBase i]
  exact LeftRootInversionIndices.isPositiveRootClosed G.rootBase _

/-- The tangent of the simple root morphism of `i` vanishes on the ideal of the root subgroup of
`i`. -/
theorem simpleKills : ∀ b ∈ G.rootSubsetIdeal {(i : G.rootIndex)} (simpleClosed G i),
    gaAffineGroupTangent (G.simpleRootMap i) b = 0 := by
  apply (tangent_mem_hopfQuotient_iff _ _).mp
  change gaAffineGroupTangent (G.simpleRootMap i) ∈
    (hopfTangentImage (G.rootSubsetIdeal {(i : G.rootIndex)} (simpleClosed G i))).toSubmodule
  rw [G.singletonRootTangent _ (G.rootBase.isPos_of_mem_support i.property)]
  exact G.simpleRootMap_tangent_mem i

/-- Equal closed sets of positive roots give isomorphic root-subgroup varieties. -/
def supportIso (R S : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R) (hS : IsPositiveRootClosed G.rootBase S)
    (h : R = S) : (GroupActions.rootSubsetVariety G R hR).toOver ≅
      (GroupActions.rootSubsetVariety G S hS).toOver := by
  subst S
  exact Iso.refl _

private theorem supportIso_comp (R S : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R) (hS : IsPositiveRootClosed G.rootBase S)
    (h : R = S) : (supportIso G R S hR hS h).hom ≫ GroupActions.rootSubsetInclusion G S hS =
      GroupActions.rootSubsetInclusion G R hR := by
  subst S
  exact Category.id_comp _

/-- The specified positive simple-root map identifies Ga with the simple inversion subgroup. -/
def simpleRootIso : (GroupActions.additiveVariety K).toOver ≅
    (GroupActions.rootSubsetVariety G
      (leftRootInversionIndices G.rootBase (RootPairing.weylGroup.ofIdx G.rootSystem i))
      (LeftRootInversionIndices.isPositiveRootClosed G.rootBase
        (RootPairing.weylGroup.ofIdx G.rootSystem i))).toOver :=
  GroupActions.rootLineIso G i.val (G.rootBase.isPos_of_mem_support i.property)
    (simpleClosed G i) (G.simpleRootMap i) (simpleKills G i)
    (G.simpleRootMap_tangent_ne_zero i) ≪≫ supportIso G {(i : G.rootIndex)}
      (leftRootInversionIndices G.rootBase (RootPairing.weylGroup.ofIdx G.rootSystem i))
      (simpleClosed G i) (LeftRootInversionIndices.isPositiveRootClosed G.rootBase _)
      (leftRootInversionIndices_simple G.rootBase i).symm

/-- The simple root-line isomorphism retains the specified additive morphism into the group. -/
theorem simpleRootIso_inclusion :
    (simpleRootIso G i).hom ≫ GroupActions.rootSubsetInclusion G
      (leftRootInversionIndices G.rootBase (RootPairing.weylGroup.ofIdx G.rootSystem i))
      (LeftRootInversionIndices.isPositiveRootClosed G.rootBase
        (RootPairing.weylGroup.ofIdx G.rootSystem i)) =
        GroupActions.gaMorphism G (G.simpleRootMap i) := by
  change (_ ≫ (supportIso G _ _ _ _ _).hom) ≫ GroupActions.rootSubsetInclusion G _ _ = _
  rw [Category.assoc, supportIso_comp]
  exact GroupActions.rootLineIso_hom_comp G i.val
    (G.rootBase.isPos_of_mem_support i.property) (simpleClosed G i)
    (G.simpleRootMap i) (simpleKills G i) (G.simpleRootMap_tangent_ne_zero i)

end
end SchubertGeometry
