module

public import SchubertCounting.GroupActions.Varieties.FunctionFieldDimension
public import SchubertCounting.GroupActions.Rosenlicht.BaseFields
public import SchubertCounting.GroupActions.Varieties.ImageClosure
public import Mathlib.FieldTheory.FinTrdeg

/-! # Dimension bounds for dominant morphisms and images

An injection of function fields bounds the dimension of the target of a dominant
morphism. Factoring through the reduced closure of an image gives the corresponding
bound on image dimension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

namespace GroupActions.Variety

noncomputable section

universe u
variable {K : Type u} [Field K] {X Y : GroupActions.Variety K}

/-- A dominant morphism of irreducible varieties cannot increase dimension. -/
theorem natDim_le_of_dominant [IrreducibleSpace X.scheme] [IrreducibleSpace Y.scheme]
    (f : X.toOver ⟶ Y.toOver) [IsDominant f.left] : Y.natDim ≤ X.natDim := by
  let : X.scheme.Over (Spec (.of K)) := ⟨X.toSpec⟩
  let : Y.scheme.Over (Spec (.of K)) := ⟨Y.toSpec⟩
  let : IsIntegral X.scheme := isIntegral_of_irreducibleSpace_of_isReduced X.scheme
  let : IsIntegral Y.scheme := isIntegral_of_irreducibleSpace_of_isReduced Y.scheme
  have : LocallyOfFiniteType (X.scheme ↘ Spec (.of K)) := X.locallyOfFiniteType
  have : Algebra.EssFiniteType K X.scheme.functionField := inferInstance
  have : f.left.IsOver (Spec (.of K)) := ⟨f.w⟩
  have h := trdeg_le_of_injective
    (functionFieldAlgHom K (X := X.scheme) (Y := Y.scheme) f.left)
    (functionFieldAlgHom K (X := X.scheme) (Y := Y.scheme) f.left).injective
  rw [X.natDim_functionField, Y.natDim_functionField]
  exact Cardinal.toNat_le_toNat h (trdeg_lt_aleph0 K X.scheme.functionField)

/-- A dominant morphism of irreducible varieties bounds Krull dimension. -/
theorem dim_le_of_dominant [IrreducibleSpace X.scheme] [IrreducibleSpace Y.scheme]
    (f : X.toOver ⟶ Y.toOver) [IsDominant f.left] : Y.dim ≤ X.dim := by
  rw [← X.natDim_cast, ← Y.natDim_cast]
  exact_mod_cast natDim_le_of_dominant f

/-- The closure of the image of an irreducible variety has at most its dimension. -/
theorem dim_closure_range_le [IrreducibleSpace X.scheme] (f : X.toOver ⟶ Y.toOver) :
    topologicalKrullDim (closure (Set.range f.left)) ≤ X.dim := by
  rw [← imageClosureVariety_dim f]
  exact dim_le_of_dominant (imageClosureMap f)

end
end GroupActions.Variety
