module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRankOneData
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRoots
public import SchubertCounting.ReductiveGroups.Groups.Cells.SchubertCellRankOne

/-!
# Root-data Bruhat multiplication relations

The fixed Borel, torus and rank-one root maps give a Bruhat system whose word
representatives coincide with the Weyl representatives of the reductive datum.
-/

@[expose] public section

noncomputable section
namespace ReductiveGroups.ReductiveGroupData
open TauCeti
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (G : ReductiveGroupData K)

/-- An ambient point transports root subspaces by a specified permutation of roots. -/
def rootPointTransport (g : G.points) (σ : Equiv.Perm G.rootIndex) : Prop :=
  ∀ r, (G.rootWeightSpace r).map
      ((affineGroupAdjointLieEquiv g).toLinearEquiv : G.tangent →ₗ[K] G.tangent) =
    G.rootWeightSpace (σ r)

/-- The chosen Borel, torus and simple-root pairs satisfy the Bruhat multiplication relations. -/
theorem isBruhatSystem : IsBruhatSystem G.rootBase G.borelPoints G.torusPoints
    G.reflectionPoint G.rootPointTransport
    (fun i c => gaParameterPoint (G.simpleRootMap i) c)
    (fun i c => gaParameterPoint (G.negativeSimpleRootMap i) c) :=
  reductive_isBruhatSystem G.torusIdeal G.borelIdeal G.borel_le_torus G.isMaximalTorus
    G.isBorel G.torusSplit G.split_surjective G.split_eq_zero G.reductive

/-- The word representative from the Bruhat system is the chosen Weyl representative. -/
theorem weylPoint_eq (w : G.weylGroup) :
    G.weylPoint w = weylElementPoint G.reflectionPoint G.rootBase w := by
  rfl

end ReductiveGroups.ReductiveGroupData
