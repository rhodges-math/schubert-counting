module

public import SchubertCounting.GroupActions.Varieties.GroupGeneration
public import SchubertCounting.ReductiveGroups.Groups.Cells.BruhatSubgroup
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupBruhatSystem
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupBruhatDisjoint
public import Batteries.Linter

/-! # Bruhat decomposition of reductive group points

The Bruhat union contains the open big cell and hence the whole group.
-/

@[expose] public section

namespace SchubertGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroups.ReductiveGroupData K)

private theorem longest_mem_bruhat :
    G.longestPoint ∈ G.isBruhatSystem.doubleCosetSubgroup := by
  refine ⟨G.longestElement, ?_⟩
  rw [← G.weylPoint_eq]
  exact ReductiveGroups.mem_subgroupDoubleCoset_self G.borelPoints G.longestPoint

private theorem oppositeUnipotent_le_bruhat :
    G.oppositeUnipotentPoints ≤ G.isBruhatSystem.doubleCosetSubgroup := by
  intro g hg
  let H := G.isBruhatSystem.doubleCosetSubgroup
  have hu : G.longestPoint⁻¹ * g * G.longestPoint ∈ G.unipotentPoints :=
    (G.conj_mem_oppositeUnipotent _).mp (by
      simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hg)
  have hb : G.longestPoint⁻¹ * g * G.longestPoint ∈ H :=
    G.isBruhatSystem.borel_le_doubleCosetSubgroup (G.unipotent_le_borel hu)
  have hw : G.longestPoint ∈ H := longest_mem_bruhat G
  have hm := H.mul_mem (H.mul_mem hw hb) (H.inv_mem hw)
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hm

private theorem bruhatSubgroup_eq_top : G.isBruhatSystem.doubleCosetSubgroup = ⊤ := by
  apply top_unique
  rw [← oppositeUnipotent_borel_generate G]
  exact sup_le (oppositeUnipotent_le_bruhat G)
    G.isBruhatSystem.borel_le_doubleCosetSubgroup

/-- Every group point lies in a Bruhat double coset. -/
theorem bruhatDecomposition (g : G.points) :
    ∃ w : G.weylGroup,
      g ∈ ReductiveGroups.subgroupDoubleCoset G.borelPoints (G.weylPoint w) := by
  have hg : g ∈ G.isBruhatSystem.doubleCosetSubgroup := by
    rw [bruhatSubgroup_eq_top]
    exact Subgroup.mem_top g
  obtain ⟨w, hw⟩ := hg
  exact ⟨w, by simpa only [G.weylPoint_eq] using hw⟩

/-- Two Bruhat double cosets containing the same group point have equal Weyl indices. -/
theorem bruhatDecomposition_unique {v w : G.weylGroup} {g : G.points}
    (hv : g ∈ ReductiveGroups.subgroupDoubleCoset G.borelPoints (G.weylPoint v))
    (hw : g ∈ ReductiveGroups.subgroupDoubleCoset G.borelPoints (G.weylPoint w)) : v = w := by
  apply G.isBruhatSystem.eq_of_doubleCoset_inter
    (fun a ha => G.eq_one_of_weylPoint_mem_borel a (by
      simpa only [G.weylPoint_eq] using ha))
  · simpa only [G.weylPoint_eq] using hv
  · simpa only [G.weylPoint_eq] using hw

end
end SchubertGeometry
