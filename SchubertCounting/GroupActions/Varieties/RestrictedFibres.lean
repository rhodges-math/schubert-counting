module

public import SchubertCounting.GroupActions.Varieties.FibreIsomorphisms

/-! # Fibres over an open part of the base

Restricting a morphism to the inverse image of an open subset of its base preserves
the topological space and dimension of each fibre over that open subset.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology

namespace GroupActions

noncomputable section

universe u

/-- The fibre over `y` of the restriction of `f` to the preimage of an open `U` is homeomorphic to
the fibre of `f` over `y`. -/
def preimageFibreHomeomorph {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (y : U) :
    ((f ∣_ U) ⁻¹' {y}) ≃ₜ (f ⁻¹' {(y : Y)}) where
  toEquiv :=
    { toFun := fun x ↦ ⟨(f ⁻¹ᵁ U).ι x.1, by
        have hx : (f ∣_ U) x.1 = y := Set.mem_singleton_iff.mp (Set.mem_preimage.mp x.2)
        refine Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr ?_)
        rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hx]
        rfl⟩
      invFun := fun x ↦ by
        have hx : f x.1 = (y : Y) := Set.mem_singleton_iff.mp (Set.mem_preimage.mp x.2)
        have hU : x.1 ∈ f ⁻¹ᵁ U := by
          change f x.1 ∈ U
          rw [hx]
          exact y.2
        exact ⟨⟨x.1, hU⟩, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
          (Subtype.ext ((morphismRestrict_base_coe f U _).trans hx)))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  continuous_toFun := ((f ⁻¹ᵁ U).ι.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (f ⁻¹ᵁ U).ι.isOpenEmbedding.isEmbedding.continuous_iff.mpr continuous_subtypeVal

/-- Restricting the base to an open subset preserves each fibre above that open subset. -/
def fiberRestrictHomeomorph {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (y : U) :
    (f ∣_ U).fiber y ≃ₜ f.fiber (y : Y) :=
  ((f ∣_ U).fiberHomeo y).trans
    ((preimageFibreHomeomorph f U y).trans (f.fiberHomeo (y : Y)).symm)

/-- Restricting a morphism over an open subset preserves the dimensions of its fibres. -/
theorem fibre_dim_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (y : U) :
    topologicalKrullDim ((f ∣_ U).fiber y) = topologicalKrullDim (f.fiber (y : Y)) :=
  (fiberRestrictHomeomorph f U y).isHomeomorph.topologicalKrullDim_eq

end

end GroupActions
