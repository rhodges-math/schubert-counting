module

public import SchubertCounting.SchubertGeometry.Deodhar.ComponentIsomorphisms
public import SchubertCounting.SchubertGeometry.Deodhar.ParameterDimensions
public import SchubertCounting.SchubertGeometry.Cells.RichardsonDimension
public import SchubertCounting.BruhatIntervals.Words.Positive

/-! # Positive distinguished components

The unique positive distinguished subexpression has no decreasing step. Its parameter chart
and the Richardson dimension formula identify the dimensions of their varieties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry GroupActions ReductiveGroups BruhatIntervals
namespace SchubertGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroupData K) {word : List G.rootBase.support}
attribute [local irreducible] deodharParameters deodharComponentIso

end
end SchubertGeometry
