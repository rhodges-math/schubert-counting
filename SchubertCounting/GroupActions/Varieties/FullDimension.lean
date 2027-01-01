module

public import SchubertCounting.GroupActions.Varieties.ImmersionDimension
public import SchubertCounting.GroupActions.Varieties.ClosedDimension

/-! # Immersions of full dimension

The closure of an integral immersed variety has the source dimension. In an irreducible
variety, a full-dimensional immersion is dominant. Reducedness then makes this dense
immersion an open immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace
namespace GroupActions.Variety
noncomputable section
universe u
variable {K : Type u} [Field K] {X Y : GroupActions.Variety K}

/-- The closure of the image of an irreducible immersed variety has the source dimension. -/
theorem dim_closure_range_immersion (f : X.toOver ⟶ Y.toOver)
    [IsImmersion f.left] [IrreducibleSpace X.scheme] :
    topologicalKrullDim (closure (Set.range f.left)) = X.dim := by
  have h : topologicalKrullDim
      (closure ((f.left : X.scheme → Y.scheme) '' (Set.univ : Set X.scheme))) =
        topologicalKrullDim (closure (Set.univ : Set X.scheme)) :=
    dim_closure_image_immersion f Set.univ isOpen_univ.isLocallyClosed
      (IrreducibleSpace.isIrreducible_univ X.scheme)
  rw [Set.image_univ, closure_univ] at h
  exact h.trans (Homeomorph.Set.univ X.scheme).isHomeomorph.topologicalKrullDim_eq

end
end GroupActions.Variety
