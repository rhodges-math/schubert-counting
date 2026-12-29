import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.Ring

/-! # The affine cotangent bundle and the canonical one-form -/

open KaehlerDifferential

namespace Counting

noncomputable section

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The affine cotangent bundle has the symmetric algebra of the tangent
module as its coordinate ring. -/
abbrev AffineCotangentRing :=
  SymmetricAlgebra A (Module.Dual A Ω[A⁄k])

variable {k A} {L ι κ : Type*} [CommRing L] [Algebra A L]

/-- A basis of differentials trivializes the affine cotangent bundle. -/
def affineCotangentChart [Fintype ι] (b : Module.Basis ι A Ω[A⁄k]) :
    AffineCotangentRing k A ≃ₐ[A] MvPolynomial ι A := by
  classical
  exact SymmetricAlgebra.equivMvPolynomial b.dualBasis

/-- Values of the cotangent coordinates evaluate the dual basis of the
differentials. This map is the functor of points of the affine cotangent bundle. -/
def affineCotangentPoint (p : AffineCotangentRing k A →ₐ[A] L) :
    Module.Dual A Ω[A⁄k] →ₗ[A] L :=
  p.toLinearMap.comp (SymmetricAlgebra.ι A _)

/-- The canonical one-form pairs the cotangent vector with the projected tangent
vector. A basis computes the pairing by the sum of the matching coordinates. -/
def affineCotangentForm [Fintype ι] (b : Module.Basis ι A Ω[A⁄k])
    (p : AffineCotangentRing k A →ₐ[A] L) (d : Ω[A⁄k] →ₗ[A] L) : L := by
  classical
  exact ∑ i, affineCotangentPoint p (b.dualBasis i) * d (b i)

variable [Algebra k L] [IsScalarTower k A L]

/-- In coordinates given by exact differentials, the canonical form is
`∑ ξᵢ dxᵢ`. -/
theorem affineCotangentForm_exact_coordinates [Fintype ι] (b : Module.Basis ι A Ω[A⁄k])
    (x : ι → A) (hb : ∀ i, b i = D k A (x i))
    (p : MvPolynomial ι A →ₐ[A] L) (d : Derivation k A L) :
    affineCotangentForm b (p.comp (affineCotangentChart b).toAlgHom) d.liftKaehlerDifferential =
      ∑ i, p (MvPolynomial.X i) * d (x i) := by
  classical
  unfold affineCotangentForm
  apply Finset.sum_congr rfl
  intro i _
  have hxi : affineCotangentPoint (p.comp (affineCotangentChart b).toAlgHom) (b.dualBasis i) =
      p (MvPolynomial.X i) := by
    change p (affineCotangentChart b (SymmetricAlgebra.ι A _ (b.dualBasis i))) = _
    rw [affineCotangentChart, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  rw [hxi, hb, Derivation.liftKaehlerDifferential_comp_D]

end

end Counting
