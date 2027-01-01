module

public import SchubertCounting.SchubertGeometry.Deodhar.RichardsonCover
public import SchubertCounting.BruhatIntervals.Words.Subword
public import SchubertCounting.SchubertGeometry.Parabolics.Order
public import SchubertCounting.SchubertGeometry.Cells.OppositeClosure
public import SchubertCounting.SchubertGeometry.Cells.ActionPoints
public import Batteries.Linter

/-! # Bruhat comparison from a nonempty Richardson stratum

The Deodhar cover supplies a subexpression ending at the opposite-cell label.
Its selected subword places that label below the ordinary-cell label.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry GroupActions ReductiveGroups BruhatIntervals
namespace SchubertGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroupData K)

/-- An open Richardson stratum with a scheme point has Bruhat-comparable indices. -/
theorem richardsonCell_order (a b : G.weylGroup)
    (x : (richardsonCell G a b).scheme) : WeylBruhatLE G.rootBase a b := by
  obtain ⟨word, hred, hword⟩ := (weylCoxeterSystem G.rootBase).exists_isReduced b
  rw [weylCoxeterSystem_wordProd] at hword
  subst b
  have hx : (richardsonCellInclusion G a (simpleWeylWord G.rootBase word)).left x ∈
      Set.range (richardsonCellInclusion G a (simpleWeylWord G.rootBase word)).left := ⟨x, rfl⟩
  rw [← deodharRichardson_cover G word hred a] at hx
  obtain ⟨e, _⟩ := Set.mem_iUnion.mp hx
  have hle := (weylCoxeterSystem G.rootBase).bruhatLE_wordProd_of_sublist hred
    e.val.selectedWord_sublist
  rw [e.val.wordProd_selectedWord, e.property.2, weylCoxeterSystem_wordProd] at hle
  exact (weyl_bruhat_iff G.rootBase a (simpleWeylWord G.rootBase word)).mpr hle

private theorem weylFlag_mem_opposite_iff (a z : G.weylGroup) :
    weylFlagPoint G z ∈ Set.range (GroupActions.Variety.mapPoints
      (X := oppositeSchubertVariety G a) (Y := flagVariety G)
      (oppositeSchubertInclusion G a)) ↔ WeylBruhatLE G.rootBase a z := by
  rw [oppositeSchubert_points_cells]
  constructor
  · intro hz
    obtain ⟨v, hav, hcell⟩ := Set.mem_iUnion₂.mp hz
    rw [oppositeSchubertCell_points_range] at hcell
    have hvz := oppositeSchubertOrbits_disjoint G hcell (MulAction.mem_orbit_self _)
    simpa only [hvz] using hav
  · intro haz
    refine Set.mem_iUnion₂.mpr ⟨z, haz, ?_⟩
    rw [oppositeSchubertCell_points_range]
    exact MulAction.mem_orbit_self _

/-- A Weyl flag belongs to the Richardson variety exactly for a Bruhat interval label. -/
theorem weylFlag_mem_richardson_iff (a b z : G.weylGroup) :
    weylFlagPoint G z ∈
      Set.range (GroupActions.Variety.mapPoints (richardsonInclusion G a b)) ↔
        WeylBruhatLE G.rootBase a z ∧ WeylBruhatLE G.rootBase z b := by
  rw [richardson_points_range, Set.mem_inter_iff, weylFlag_mem_schubert_iff,
    weylFlag_mem_opposite_iff]
  exact and_comm

end
end SchubertGeometry
