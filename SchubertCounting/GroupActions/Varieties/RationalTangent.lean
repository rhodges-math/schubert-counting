module

public import SchubertCounting.GroupActions.Varieties.PointCotangent
public import SchubertCounting.GroupActions.Varieties.TangentMaps

/-! # Tangent vectors at rational scheme points

A rational point evaluates its local ring in the ground field. Its evaluation kernel
is the maximal ideal, so stalk cotangent duality agrees with point derivations.
-/

@[expose] public section

namespace GroupActions

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- Evaluation of the local ring at a rational point as a ground-field algebra map. -/
def rationalStalkPoint (p : Spec (.of K) ⟶ X) (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) :
    X.presheaf.stalk (p (IsLocalRing.closedPoint K)) →ₐ[K] K := by
  refine { (Scheme.stalkClosedPointTo p).hom with commutes' := ?_ }
  intro c
  have h : CommRingCat.ofHom
      (algebraMap K (X.presheaf.stalk (p (IsLocalRing.closedPoint K)))) ≫
        Scheme.stalkClosedPointTo p = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← X.fromSpecStalk_comp_over (k := K), ← Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hp, Spec.map_id]
  exact congrArg (fun f => f c) h

/-- Rational-point evaluation uses the canonical local-ring homomorphism. -/
@[simp]
theorem rationalStalkPoint_apply (p : Spec (.of K) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (a : X.presheaf.stalk (p (IsLocalRing.closedPoint K))) :
    rationalStalkPoint p hp a = Scheme.stalkClosedPointTo p a := rfl

/-- At a rational point, the cotangent dual is the module of point derivations. -/
def rationalTangentEquivDerivation (p : Spec (.of K) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) :
    tangentSpaceOver K X (p (IsLocalRing.closedPoint K)) ≃ₗ[K]
      Derivation K (X.presheaf.stalk (p (IsLocalRing.closedPoint K)))
        (PointAlgebra (rationalStalkPoint p hp)) :=
  localTangentEquivDerivation (rationalStalkPoint p hp)

end

end GroupActions
