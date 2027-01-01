module

public import SchubertCounting.GroupActions.Varieties.TangentMaps
public import SchubertCounting.GroupActions.Varieties.AffineVariety
public import SchubertCounting.GroupActions.Varieties.VarietyTangent
public import TauCeti.AlgebraicGeometry.TangentSpace.Affine
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.Pi
import all TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import all TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import all TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! # Affine coordinates and the ground-ring stalk action

On an affine scheme over the ground ring, the scheme-theoretic ground-ring map to a
stalk is the coordinate-algebra map followed by localization. This identifies the scalar
actions in coordinate cotangent spaces and scheme cotangent spaces.
-/

@[expose] public section

namespace GroupActions

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (K A : Type u) [CommRing K] [CommRing A] [Algebra K A]

/-- The spectrum of a ground-ring algebra, with its canonical structure morphism. -/
@[instance_reducible]
def affineSpecOver : (Spec (.of A)).Over (Spec (.of K)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap K A))⟩

/-- On an affine scheme the ground-ring map into a stalk is the composite through coordinates. -/
theorem affine_baseRingToStalk (x : Spec (.of A)) :
    @Scheme.baseRingToStalk K inferInstance (Spec (.of A)) (affineSpecOver K A) x =
      (StructureSheaf.toStalk A x).hom.comp (algebraMap K A) := by
  change (((Scheme.ΓSpecIso (.of K)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop) ≫
      (Spec (.of A)).presheaf.germ ⊤ x trivial).hom = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

section Field

variable {k H : Type u} [Field k] [CommRing H] [Algebra k H]

/-- Scalar multiplication on the cotangent module of an ideal agrees for equal algebra
structures. -/
theorem cotangent_smul_congr {S : Type u} [CommRing S] (I : Ideal S)
    (P Q : Algebra k S) (h : P = Q) (r : k) (q : I.Cotangent) :
    (letI := P; r • q) = (letI := Q; r • q) := by
  subst Q
  rfl

/-- Coordinate cotangent classes identify with the affine cotangent space. -/
def affineCotangentEquiv (f : H →ₐ[k] k) :
    letI : Algebra k ((Spec (.of H)).presheaf.stalk (AlgHom.kernelPoint f)) :=
      @Scheme.stalkBaseAlgebra k inferInstance (Spec (.of H)) (affineSpecOver k H)
        (AlgHom.kernelPoint f)
    (pointIdeal f).Cotangent ≃ₗ[k]
      @TauCeti.AlgebraicGeometry.ZariskiCotangentSpace (Spec (.of H))
        (AlgHom.kernelPoint f) := by
  letI : Algebra k ((Spec (.of H)).presheaf.stalk (AlgHom.kernelPoint f)) :=
    @Scheme.stalkBaseAlgebra k inferInstance (Spec (.of H)) (affineSpecOver k H)
      (AlgHom.kernelPoint f)
  have hAlg : AlgHom.kernelStalkBaseAlgebra f =
      @Scheme.stalkBaseAlgebra k inferInstance (Spec (.of H)) (affineSpecOver k H)
        (AlgHom.kernelPoint f) := by
    apply Algebra.algebra_ext
    intro r
    exact (congrArg (fun g => g r)
      (affine_baseRingToStalk k H (AlgHom.kernelPoint f))).symm
  refine { toEquiv := (AlgHom.kernelCotangentLinearEquivZariski f).toEquiv
           map_add' := (AlgHom.kernelCotangentLinearEquivZariski f).map_add
           map_smul' := ?_ }
  intro r q
  have h := (AlgHom.kernelCotangentLinearEquivZariski f).map_smul r q
  exact h.trans (cotangent_smul_congr
    (IsLocalRing.maximalIdeal ((Spec (.of H)).presheaf.stalk (AlgHom.kernelPoint f)))
    _ _ hAlg r ((AlgHom.kernelCotangentLinearEquivZariski f) q))

/-- The cotangent comparison is localization on underlying quotient classes. -/
@[simp]
theorem affineCotangentEquiv_apply (f : H →ₐ[k] k) (q : (pointIdeal f).Cotangent) :
    affineCotangentEquiv f q = AlgHom.kernelCotangentLinearEquivZariski f q := rfl

/-- Affine tangent vectors identify with derivations of the coordinate algebra at the point. -/
def affineTangentEquivDerivation (f : H →ₐ[k] k) :
    @tangentSpaceOver k inferInstance (Spec (.of H)) (affineSpecOver k H)
        (AlgHom.kernelPoint f) ≃ₗ[k]
      Derivation k H (PointAlgebra f) := by
  letI : Algebra k ((Spec (.of H)).presheaf.stalk (AlgHom.kernelPoint f)) :=
    @Scheme.stalkBaseAlgebra k inferInstance (Spec (.of H)) (affineSpecOver k H)
      (AlgHom.kernelPoint f)
  exact (affineCotangentEquiv f).dualMap.trans (pointCotangentEquivDerivation f)

/-- Affine tangent coordinates evaluate the first-order displacement in the local ring. -/
@[simp]
theorem affineTangentEquivDerivation_apply (f : H →ₐ[k] k)
    (d : @tangentSpaceOver k inferInstance (Spec (.of H)) (affineSpecOver k H)
      (AlgHom.kernelPoint f)) (a : H) :
    PointAlgebra.algEquivSelf f (affineTangentEquivDerivation f d a) =
      d (affineCotangentEquiv f (pointCotangentClass f a)) := rfl

variable {J : Type u} [CommRing J] [Algebra k J]

private theorem affineSpecMapIsOver (f : H →ₐ[k] J) :
    @HomIsOver Scheme inferInstance (Spec (.of J)) (Spec (.of H))
      (Spec.map (CommRingCat.ofHom f.toRingHom)) (Spec (.of k))
      (affineSpecOver k J) (affineSpecOver k H) := by
  refine @HomIsOver.mk Scheme inferInstance (Spec (.of J)) (Spec (.of H))
    (Spec.map (CommRingCat.ofHom f.toRingHom)) (Spec (.of k))
    (affineSpecOver k J) (affineSpecOver k H) ?_
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k H)) =
      Spec.map (CommRingCat.ofHom (algebraMap k J))
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact f.commutes r

/-- On affine spectra, the tangent map is the dual of the stalk cotangent map. -/
@[no_expose]
def affineTangentMap (f : H →ₐ[k] J) (g : J →ₐ[k] k) :
    @tangentSpaceOver k inferInstance (Spec (.of J)) (affineSpecOver k J)
      (AlgHom.kernelPoint g) →ₗ[k]
    @tangentSpaceOver k inferInstance (Spec (.of H)) (affineSpecOver k H)
      (AlgHom.kernelPoint (g.comp f)) :=
  @tangentMapOver k inferInstance (Spec (.of J)) (Spec (.of H))
    (affineSpecOver k J) (affineSpecOver k H)
    (Spec.map (CommRingCat.ofHom f.toRingHom)) (affineSpecMapIsOver f)
    (AlgHom.kernelPoint g)

/-- Cotangent localization commutes with the map of affine schemes. -/
private theorem affineCotangentEquiv_map (f : H →ₐ[k] J) (g : J →ₐ[k] k)
    (q : (pointIdeal (g.comp f)).Cotangent) :
    @stalkCotangentMap k inferInstance (Spec (.of J)) (Spec (.of H))
        (affineSpecOver k J) (affineSpecOver k H)
        (Spec.map (CommRingCat.ofHom f.toRingHom)) (affineSpecMapIsOver f)
        (AlgHom.kernelPoint g) (affineCotangentEquiv (g.comp f) q) =
      affineCotangentEquiv g (pointCotangentMap f g q) := by
  let : (Spec (.of J)).Over (Spec (.of k)) := affineSpecOver k J
  let : (Spec (.of H)).Over (Spec (.of k)) := affineSpecOver k H
  let : (Spec.map (CommRingCat.ofHom f.toRingHom)).IsOver (Spec (.of k)) :=
    affineSpecMapIsOver f
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ q
  change _ = affineCotangentEquiv g
    (Ideal.toCotangent (pointIdeal g) ⟨f a, a.2⟩)
  rw [affineCotangentEquiv_apply, affineCotangentEquiv_apply]
  erw [AlgHom.kernelCotangentLinearEquivZariski_toCotangent,
    AlgHom.kernelCotangentLinearEquivZariski_toCotangent]
  erw [stalkCotangentMap_toCotangent]
  apply congrArg (Ideal.toCotangent _)
  apply Subtype.ext
  exact stalkMap_toStalk_apply (CommRingCat.ofHom f.toRingHom)
    (AlgHom.kernelPoint g) a

end Field

section Polynomial

universe v w

variable {k : Type (max v w)} [Field k] {ι : Type w}

/-- Polynomial affine tangent vectors are their values on the coordinate functions. -/
def affinePolynomialTangentEquiv (t : ι → k) :
    @tangentSpaceOver k inferInstance (Spec (.of (MvPolynomial ι k)))
      (affineSpecOver k (MvPolynomial ι k))
      (AlgHom.kernelPoint (MvPolynomial.aeval t)) ≃ₗ[k] (ι → k) :=
  (affineTangentEquivDerivation (MvPolynomial.aeval t)).trans
    ((MvPolynomial.mkDerivationEquiv k).symm.trans
      (LinearEquiv.piCongrRight fun _ =>
        (PointAlgebra.algEquivSelf (MvPolynomial.aeval t)).toLinearEquiv))

/-- Tangent coordinates evaluate the local first-order classes of the polynomial variables. -/
@[simp]
theorem affinePolynomialTangentEquiv_apply (t : ι → k)
    (d : @tangentSpaceOver k inferInstance (Spec (.of (MvPolynomial ι k)))
      (affineSpecOver k (MvPolynomial ι k))
      (AlgHom.kernelPoint (MvPolynomial.aeval t))) (j : ι) :
    affinePolynomialTangentEquiv t d j =
      d (affineCotangentEquiv (MvPolynomial.aeval t)
        (pointCotangentClass (MvPolynomial.aeval t) (MvPolynomial.X j))) := rfl

end Polynomial

end

end GroupActions
