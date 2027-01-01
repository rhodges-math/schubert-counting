module

public import SchubertCounting.SchubertGeometry.Cells.ConjugatedRoot

/-! # Affine charts on Schubert cells

The Weyl-translated opposite chart realizes the inversion-root subgroup as its Schubert cell.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology

namespace SchubertGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroups.ReductiveGroupData K)

/-- The root-cell morphism is its closed root embedding followed by the opposite flag chart. -/
theorem schubertRootMorphism_chart (w : G.weylGroup) :
    schubertOppositeMorphism G w ≫ flagChartMorphism G (G.weylPoint w) =
      schubertRootMorphism G w := by
  apply GroupActions.Variety.mapPoints_injective
  funext x
  have hc : flagChartPoint G (G.weylPoint w)
      (GroupActions.Variety.mapPoints (schubertOppositeMorphism G w) x) =
      flagProjection G ((schubertUnipotentPointsEquiv G w x : G.points) * G.weylPoint w) := by
    change flagProjection G (G.weylPoint w *
      (GroupActions.oppositeUnipotentPointsMulEquiv G
        (GroupActions.Variety.mapPoints (schubertOppositeMorphism G w) x) : G.points)) = _
    rw [schubertOppositeMorphism_points]
    congr 1
    group
  exact (GroupActions.Variety.mapPoints_comp (schubertOppositeMorphism G w)
    (flagChartMorphism G (G.weylPoint w)) x).trans
      ((flagChartMorphism_points G (G.weylPoint w) _).trans
        ((congrArg (flagVarietyPointsEquiv G) hc).trans
          (schubertRootMorphism_points G w x).symm))

/-- The inversion-root morphism is a locally closed embedding into the flag variety. -/
instance schubertRoot_isPreimmersion (w : G.weylGroup) :
    IsPreimmersion (schubertRootMorphism G w).left := by
  rw [← schubertRootMorphism_chart]
  change IsPreimmersion ((schubertOppositeMorphism G w).left ≫
    (flagChartMorphism G (G.weylPoint w)).left)
  infer_instance

/-- Inversion-root coordinates identify their affine subgroup with the Schubert cell. -/
def schubertCellIso (w : G.weylGroup) :
    (schubertUnipotent G w).toOver ≅ (schubertCell G w).toOver :=
  GroupActions.Variety.pointImageIso (schubertRootMorphism G w) (schubertCellInclusion G w)
    (schubertRootMorphism_range G w)

/-- The affine-cell isomorphism commutes with the two maps to the flag variety. -/
theorem schubertCellIso_hom_comp (w : G.weylGroup) :
    (schubertCellIso G w).hom ≫ schubertCellInclusion G w = schubertRootMorphism G w :=
  GroupActions.Variety.pointImageIso_hom_comp _ _ (schubertRootMorphism_range G w)

/-- A Schubert cell has dimension its Weyl inversion count. -/
theorem schubertCell_dim (w : G.weylGroup) :
    (schubertCell G w).dim = ReductiveGroups.rootInversionCount G.rootBase w :=
  (GroupActions.Variety.dim_eq_of_iso _ (schubertCellIso G w)).symm.trans
    (schubertUnipotent_dim G w)

end
end SchubertGeometry
