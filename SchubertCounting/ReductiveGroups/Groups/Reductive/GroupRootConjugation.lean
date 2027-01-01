module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootCoordinates
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupOppositePoints
public import SchubertCounting.ReductiveGroups.Groups.GaCoordinates.GaConjugateTangent
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootTransport

/-!
# Conjugation of closed root-support subgroups

Inverse Weyl representatives send root-support groups into closed subgroups
whose tangents contain the transformed root spaces. Inversion supports land in
the opposite unipotent subgroup, and positive noninversion supports land in the
unipotent subgroup.
-/

@[expose] public section

noncomputable section
namespace ReductiveGroups.ReductiveGroupData
open TauCeti
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (G : ReductiveGroupData K)

private theorem weylPoint_inv_rootWeightSpace (w : G.weylGroup) (r : G.rootIndex) :
    (G.rootWeightSpace r).map
      ((affineGroupAdjointLieEquiv (G.weylPoint w)⁻¹).toLinearEquiv.toLinearMap) =
      G.rootWeightSpace (G.rootSystem.weylGroupToPerm w⁻¹ r) := by
  have hcomp :
      ((affineGroupAdjointLieEquiv (G.weylPoint w)⁻¹ ).toLinearEquiv.toLinearMap).comp
        ((affineGroupAdjointLieEquiv (G.weylPoint w)).toLinearEquiv.toLinearMap) =
      LinearMap.id := by
    apply LinearMap.ext
    intro d
    change affineGroupAdjointRepresentation (G.weylPoint w)⁻¹
      (affineGroupAdjointRepresentation (G.weylPoint w) d) = d
    rw [← mul_apply_eq_comp, ← map_mul]
    simp
  have h := congrArg (fun S : Submodule K G.tangent => S.map
    ((affineGroupAdjointLieEquiv (G.weylPoint w)⁻¹ ).toLinearEquiv.toLinearMap))
      (G.weylPoint_rootWeightSpace w (G.rootSystem.weylGroupToPerm w⁻¹ r))
  simp only [← Submodule.map_comp, hcomp, Submodule.map_id] at h
  simpa only [map_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using h.symm

/-- Inverse Weyl conjugation carries a closed root-support group into any closed
subgroup whose tangent contains its transformed root spaces. -/
theorem rootSubsetPoints_weyl_conj_mem (w : G.weylGroup) (R : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R)
    (I : HopfIdeal K G.coordinateAlgebra)
    (hI : ∀ r ∈ R, G.rootWeightSpace (G.rootSystem.weylGroupToPerm w⁻¹ r) ≤
      (hopfTangentImage I).toSubmodule)
    (g : G.points) (hg : g ∈ G.rootSubsetPoints R hR) :
    (G.weylPoint w)⁻¹ * g * G.weylPoint w ∈ CommHopfAlgCat.quotientPointsSubgroup
      (CommHopfAlgCat.of K G.coordinateAlgebra) I (CommAlgCat.of K K) := by
  have h := G.rootSubsetPoints_conj_mem (G.weylPoint w)⁻¹ R hR I
    (fun r hr => by
      rw [G.weylPoint_inv_rootWeightSpace w r]
      exact hI r hr) g hg
  simpa only [inv_inv] using h

/-- A Weyl representative carries negative-transformed root supports into the opposite group. -/
theorem rootSubsetPoints_conj_opposite (w : G.weylGroup) (R : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R)
    (hneg : ∀ r ∈ R, ¬ G.rootBase.IsPos (G.rootSystem.weylGroupToPerm w⁻¹ r))
    (g : G.points) (hg : g ∈ G.rootSubsetPoints R hR) :
    (G.weylPoint w)⁻¹ * g * G.weylPoint w ∈ G.oppositeUnipotentPoints := by
  apply G.rootSubsetPoints_weyl_conj_mem w R hR G.oppositeUnipotentIdeal ?_ g hg
  intro r hr
  change _ ≤ G.oppositeUnipotentTangent.toSubmodule
  rw [G.oppositeUnipotentTangent_eq_sum]
  exact le_iSup₂_of_le (G.rootSystem.weylGroupToPerm w⁻¹ r) (hneg r hr) le_rfl

/-- A Weyl representative carries positive-transformed root supports into the unipotent group. -/
theorem rootSubsetPoints_conj_unipotent (w : G.weylGroup) (R : Set G.rootIndex)
    (hR : IsPositiveRootClosed G.rootBase R)
    (hpos : ∀ r ∈ R, G.rootBase.IsPos (G.rootSystem.weylGroupToPerm w⁻¹ r))
    (g : G.points) (hg : g ∈ G.rootSubsetPoints R hR) :
    (G.weylPoint w)⁻¹ * g * G.weylPoint w ∈ G.unipotentPoints :=
  G.rootSubsetPoints_weyl_conj_mem w R hR G.unipotentIdeal
    (fun r hr => G.rootWeightSpace_le_unipotent _ (hpos r hr)) g hg

/-- Inversion-root points conjugate into the opposite unipotent subgroup. -/
theorem inversionPoints_conj_opposite (w : G.weylGroup) (g : G.points)
    (hg : g ∈ G.rootSubsetPoints (leftRootInversionIndices G.rootBase w)
      (LeftRootInversionIndices.isPositiveRootClosed G.rootBase w)) :
    (G.weylPoint w)⁻¹ * g * G.weylPoint w ∈ G.oppositeUnipotentPoints :=
  G.rootSubsetPoints_conj_opposite w _
    (LeftRootInversionIndices.isPositiveRootClosed G.rootBase w)
    (fun r hr => (mem_leftRootInversionIndices G.rootBase w r).mp hr |>.2) g hg

/-- Positive noninversion-root points conjugate into the unipotent subgroup. -/
theorem noninversionPoints_conj_unipotent (w : G.weylGroup) (g : G.points)
    (hg : g ∈ G.rootSubsetPoints
      {r | G.rootBase.IsPos r ∧ r ∉ leftRootInversionIndices G.rootBase w}
      (PositiveRootClosedSets.isPositiveRootClosed G.rootBase w)) :
    (G.weylPoint w)⁻¹ * g * G.weylPoint w ∈ G.unipotentPoints := by
  apply G.rootSubsetPoints_conj_unipotent w _
    (PositiveRootClosedSets.isPositiveRootClosed G.rootBase w) ?_ g hg
  intro r hr
  by_contra hneg
  exact hr.2 ((mem_leftRootInversionIndices G.rootBase w r).mpr ⟨hr.1, hneg⟩)

end ReductiveGroups.ReductiveGroupData
