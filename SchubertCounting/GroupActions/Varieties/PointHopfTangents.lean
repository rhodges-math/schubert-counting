module

public import SchubertCounting.GroupActions.Varieties.PointDerivations
public import SchubertCounting.GroupActions.Varieties.AffineTangent
public import SchubertCounting.GroupActions.Varieties.AffineGroup
public import SchubertCounting.GroupActions.Varieties.AffineMonoid
public import SchubertCounting.GroupActions.Varieties.ClosedSubgroup
public import SchubertCounting.GroupActions.Varieties.VarietyTangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product
public import TauCeti.Algebra.DualNumber.Convolution

/-! # Point derivations at the counit

The coefficient algebra of the counit point agrees with the counit coefficient algebra used
for affine-group tangent Lie algebras. Their derivation spaces consequently identify linearly.

## Main definitions

* `GroupActions.counitPointCoefficientEquiv`: the comparison of coefficient modules.
* `GroupActions.counitPointDerivEquiv`: the comparison of derivation spaces.
-/

@[expose] public section

namespace GroupActions

noncomputable section

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Bialgebra R A]

/-- The counit point coefficient module is the counit coefficient module of the bialgebra. -/
def counitPointCoefficientEquiv :
    PointAlgebra (Bialgebra.counitAlgHom R A) ≃ₗ[A] TauCeti.Bialgebra.CounitAlgebra R A R where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    let z : R := PointAlgebra.algEquivSelf (Bialgebra.counitAlgHom R A) x
    change (Bialgebra.counitAlgHom R A a * z : R) =
      algebraMap R R (Coalgebra.counit (R := R) a) * z
    simp only [Bialgebra.counitAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- Derivations at the counit point identify with the bialgebra's tangent derivations. -/
def counitPointDerivEquiv :
    Derivation R A (PointAlgebra (Bialgebra.counitAlgHom R A)) ≃ₗ[R]
      Derivation R A (TauCeti.Bialgebra.CounitAlgebra R A R) where
  toEquiv := (counitPointCoefficientEquiv R A).compDer.toEquiv
  map_add' d e := by ext a; rfl
  map_smul' r d := by ext a; rfl

/-- The coefficient comparison preserves evaluation of tangent derivations. -/
@[simp]
theorem counitPointDerivEquiv_apply
    (d : Derivation R A (PointAlgebra (Bialgebra.counitAlgHom R A))) (a : A) :
    counitPointDerivEquiv R A d a = d a := rfl

/-- The inverse coefficient comparison preserves evaluation of tangent derivations. -/
@[simp]
theorem counitPointDerivEquiv_symm_apply
    (d : Derivation R A (TauCeti.Bialgebra.CounitAlgebra R A R)) (a : A) :
    (counitPointDerivEquiv R A).symm d a = d a := rfl

section Field

variable {K H : Type u} [Field K] [CommRing H] [Bialgebra K H]

/-- The tangent space at the identity of an affine group is its space of counit
derivations. -/
def affineTangentEquivCounitDerivation :
    @tangentSpaceOver K inferInstance (AlgebraicGeometry.Spec (.of H))
        (affineSpecOver K H) (AlgHom.kernelPoint (Bialgebra.counitAlgHom K H)) ≃ₗ[K]
      Derivation K H (TauCeti.Bialgebra.CounitAlgebra K H K) :=
  (affineTangentEquivDerivation (Bialgebra.counitAlgHom K H)).trans
    (counitPointDerivEquiv K H)

end Field

section AffineMonoid

variable {K H : Type u} [Field K] [CommRing H] [Bialgebra K H]
  [IsReduced H] [Algebra.FiniteType K H]

/-- The unit point of an affine monoid maps to the prime kernel of its counit. -/
theorem affineVariety_pointMap_one :
    (affineVariety K H).pointMap (1 : (affineVariety K H).points) =
      AlgHom.kernelPoint (Bialgebra.counitAlgHom K H) := by
  rw [congrArg (affineVariety K H).pointMap (affineMonoidPoints_one K H).symm]
  apply PrimeSpectrum.ext
  rw [AlgHom.kernelPoint_asIdeal]
  exact congrArg PrimeSpectrum.asIdeal (affinePointsEquiv_prime (Bialgebra.counitAlgHom K H))

/-- The tangent space of an affine group variety at its unit is its counit
derivation space. -/
def affineGroupTangentEquivCounitDerivation :
    (affineVariety K H).tangentSpace 1 ≃ₗ[K]
      Derivation K H (TauCeti.Bialgebra.CounitAlgebra K H K) := by
  change @tangentSpaceOver K inferInstance (AlgebraicGeometry.Spec (.of H))
    (affineSpecOver K H) ((affineVariety K H).pointMap 1) ≃ₗ[K]
      Derivation K H (TauCeti.Bialgebra.CounitAlgebra K H K)
  rw [affineVariety_pointMap_one]
  exact affineTangentEquivCounitDerivation

end AffineMonoid

section ClosedSubgroup

variable {K : Type u} [Field K]
  (A : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} K) [IsReduced A]
  (I : TauCeti.HopfIdeal K A) [IsReduced (A ⧸ I.toIdeal)]

end ClosedSubgroup

end

end GroupActions
