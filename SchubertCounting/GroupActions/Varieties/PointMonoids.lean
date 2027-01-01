module

public import SchubertCounting.GroupActions.Actions.Points
public import Mathlib.Tactic.FastInstance

/-! # The canonical monoid structure on rational points

The unit already exists for every monoid object; an antipode is only required for
inversion. Transferring this monoid through the existing point equivalence preserves
the unit of the existing group structure whenever the latter is present.
-/

@[expose] public section

noncomputable section
namespace GroupActions.Variety

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u
variable {K : Type u} [Field K]

/-- Rational points of a monoid variety form its canonical monoid. -/
instance pointsMonoid (X : GroupActions.Variety K) [MonObj X.toOver] : Monoid X.points :=
  fast_instance% X.pointsEquivOverHom.monoid

/-- The rational-point unit is the existing categorical unit morphism. -/
theorem pointsEquivOverHom_monoid_one (X : GroupActions.Variety K) [MonObj X.toOver] :
    X.pointsEquivOverHom (1 : X.points) =
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X.toOver) :=
  X.pointsEquivOverHom.apply_symm_apply 1

end GroupActions.Variety
