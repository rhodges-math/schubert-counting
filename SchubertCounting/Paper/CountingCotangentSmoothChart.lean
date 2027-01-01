module

public import SchubertCounting.Paper.CountingAffineCotangent
public import SchubertCounting.Paper.CountingCotangentSchemeChart

/-! # Exact cotangent coordinates on a smooth scheme -/

@[expose] public section

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace Counting

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

section Tangent

open GroupActions

variable {A ι : Type u} [CommRing A] [Algebra k A]

/-- A basis of the affine cotangent module computes all Zariski tangent coordinates
at a rational point. -/
noncomputable def affineTangentBasisEquiv (p : A →ₐ[k] k) (b : Module.Basis ι A Ω[A⁄k]) :
    @tangentSpaceOver k inferInstance (Spec (.of A)) (affineSpecOver k A)
      (AlgHom.kernelPoint p) ≃ₗ[k] (ι → k) :=
  (affineTangentEquivDerivation p).trans
    (((linearMapEquivDerivation k A (M := PointAlgebra p)).symm.restrictScalars k).trans
      ((b.constr k).symm.trans
        (LinearEquiv.piCongrRight fun _ => (PointAlgebra.algEquivSelf p).toLinearEquiv)))

end Tangent

end Counting
