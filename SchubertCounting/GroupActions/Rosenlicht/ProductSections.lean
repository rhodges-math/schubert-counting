module

public import SchubertCounting.GroupActions.Rosenlicht.ActionFields
public import SchubertCounting.GroupActions.Varieties.Dimension

/-!
# Point sections of products

Products of irreducible varieties over an algebraically closed field are
varieties. Each rational point of the first factor gives a section of the second
projection.

## Main definitions

* `Variety.productVariety`: the integral product as a variety.
* `Variety.pointSection`: the section attached to a rational point of the first factor.

## Main results

* `Variety.pointSection_snd`: a point section is a right inverse of the second projection.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory

namespace GroupActions.Variety

noncomputable section

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (H X : GroupActions.Variety K)
variable [IrreducibleSpace H.scheme] [IrreducibleSpace X.scheme]

/-- The product of two irreducible varieties, with its reduced finite-type structure. -/
abbrev productVariety : GroupActions.Variety K where
  scheme := (H.toOver ⊗ X.toOver).left
  toSpec := (H.toOver ⊗ X.toOver).hom
  reduced := by
    have := product_integral H X
    infer_instance
  separated := by
    change IsSeparated (Limits.pullback.fst H.toSpec X.toSpec ≫ H.toSpec)
    infer_instance
  locallyOfFiniteType := by
    change LocallyOfFiniteType (Limits.pullback.fst H.toSpec X.toSpec ≫ H.toSpec)
    infer_instance
  quasiCompact := by
    change QuasiCompact (Limits.pullback.fst H.toSpec X.toSpec ≫ H.toSpec)
    infer_instance

/-- A rational point of the first factor gives a section of the second projection. -/
def pointSection (h : H.points) : X.toOver ⟶ (productVariety H X).toOver :=
  lift (toUnit X.toOver ≫ H.pointsEquivOverHom h) (𝟙 X.toOver)

/-- A point section is a right inverse of the second projection. -/
@[simp]
theorem pointSection_snd (h : H.points) :
    pointSection H X h ≫ snd H.toOver X.toOver = 𝟙 X.toOver :=
  lift_snd _ _

private lemma toUnit_base (S : Scheme.{u}) :
    toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) := toUnit_unique _ _

private lemma point_in_section (z : (productVariety H X).points) :
    ∃ (h : H.points) (x : X.points), mapPoints (pointSection H X h) x = z := by
  let zOver := (productVariety H X).pointsEquivOverHom z
  let h := H.pointsEquivOverHom.symm (zOver ≫ fst H.toOver X.toOver)
  let x := X.pointsEquivOverHom.symm (zOver ≫ snd H.toOver X.toOver)
  refine ⟨h, x, ?_⟩
  apply (productVariety H X).pointsEquivOverHom.injective
  change X.pointsEquivOverHom x ≫ pointSection H X h = zOver
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [pointSection]
    rw [Category.assoc, lift_fst, ← Category.assoc, comp_toUnit,
      toUnit_base, Category.id_comp]
    exact H.pointsEquivOverHom.apply_symm_apply _
  · dsimp only [pointSection]
    rw [Category.assoc, lift_snd, Category.comp_id]
    exact X.pointsEquivOverHom.apply_symm_apply _

end

end GroupActions.Variety
