module

public import SchubertCounting.GroupActions.Varieties.ReductiveVariety
public import SchubertCounting.GroupActions.Varieties.BruhatPoints
public import SchubertCounting.ReductiveGroups.Groups.Cells.BruhatClosure
public import SchubertCounting.ReductiveGroups.Groups.Cells.RankOneCellClosure
public import SchubertCounting.ReductiveGroups.Groups.Cells.RankOneSweepClosed

/-! # Closure of Bruhat double cosets in the reductive group -/

@[expose] public section

noncomputable section
namespace SchubertGeometry
open CategoryTheory AlgebraicGeometry Topology ReductiveGroups TauCeti GroupActions
open scoped Pointwise
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroupData K)

private theorem simple_one_mem_closure (i : G.rootBase.support) :
    (1 : G.points) ∈ closure (subgroupDoubleCoset G.borelPoints (G.reflectionPoint i.val)) := by
  exact one_mem_closure_pointDoubleCoset G.borelPoints (G.reflectionPoint i.val)
    (G.negativeSimpleRootMap i) (fun d hd =>
      (G.isBruhatSystem.rankOne i).y_mem_doubleCoset hd)

private theorem simple_sweep_closed (i : G.rootBase.support) (Y : Set G.points)
    (hY : IsClosed Y)
    (hrel : ∀ g c, c ≠ 0 →
      (g * gaParameterPoint (G.negativeSimpleRootMap i) c ∈ Y ↔
        g * gaParameterPoint (G.simpleRootMap i) c⁻¹ * G.reflectionPoint i.val ∈ Y)) :
    IsClosed (sweepSet (fun c => gaParameterPoint (G.negativeSimpleRootMap i) c)
      (G.reflectionPoint i.val) Y) :=
  isClosed_rankOneSweep Y hY (G.simpleRootMap i) (G.negativeSimpleRootMap i)
    (G.reflectionPoint i.val) hrel

/-- A Bruhat double coset has exactly the lower double cosets in its closure. -/
theorem bruhat_doubleCoset_closure (w : G.weylGroup) :
    closure (subgroupDoubleCoset G.borelPoints (G.weylPoint w)) =
      ⋃ v : G.weylGroup, ⋃ (_ : WeylBruhatLE G.rootBase v w),
        subgroupDoubleCoset G.borelPoints (G.weylPoint v) := by
  simp only [G.weylPoint_eq]
  apply le_antisymm
  · exact G.isBruhatSystem.closure_doubleCoset_subset (isClosed_borelPoints G)
      (simple_sweep_closed G) w
  · intro g hg
    obtain ⟨v, hv, hgv⟩ := Set.mem_iUnion₂.mp hg
    exact G.isBruhatSystem.doubleCoset_subset_closure_of_le
      (simple_one_mem_closure G) hv hgv

end SchubertGeometry
