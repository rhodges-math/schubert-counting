module

public import SchubertCounting.SchubertGeometry.Cells.RichardsonActions

/-! # Point formulas for actions on flag strata

The inherited algebraic actions agree with the ambient action after inclusion in the flag variety.
-/

@[expose] public section

namespace SchubertGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroups.ReductiveGroupData K)

/-- The torus action on Richardson points commutes with the closed inclusion. -/
theorem richardson_torus_smul (v w : G.weylGroup) (t : (GroupActions.torusVariety G).points)
    (x : (richardsonVariety G v w).points) :
    GroupActions.Variety.mapPoints (richardsonInclusion G v w) (t • x) =
      t • GroupActions.Variety.mapPoints (richardsonInclusion G v w) x :=
  GroupActions.Variety.modObjOfInvariant_smul _ _ _ (richardsonInclusion G v w)
    (fun h y => richardsonVariety_torus_stable G v w h ⟨y, rfl⟩) t x

end
end SchubertGeometry
