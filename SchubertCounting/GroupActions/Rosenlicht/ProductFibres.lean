module

public import SchubertCounting.GroupActions.Rosenlicht.PointFibres
public import SchubertCounting.GroupActions.Rosenlicht.ProductSections
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Product fibres over rational points

The fibre of a product projection over a rational point is the other factor.
The identifications are scheme isomorphisms obtained from pullback pasting,
with explicit projection formulas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace GroupActions.Variety

noncomputable section

universe u

variable {K : Type u} [Field K] (H X : GroupActions.Variety K)

/-- Pullback of the first product projection over a rational point is the second factor. -/
def productFirstPointFibreIso (h : H.points) :
    (pullback (pullback.fst H.toSpec X.toSpec) h.val : Scheme) ≅ X.scheme :=
  pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso H.toSpec X.toSpec h.val ≪≫
    pullback.congrHom h.property rfl ≪≫ asIso (pullback.snd (𝟙 _) X.toSpec)

/-- The first-product fibre isomorphism is the second projection of the product. -/
theorem productFirstPointFibreIso_hom (h : H.points) :
    (productFirstPointFibreIso H X h).hom =
      pullback.fst (pullback.fst H.toSpec X.toSpec) h.val ≫
        pullback.snd H.toSpec X.toSpec := by
  simp [productFirstPointFibreIso]

/-- Pullback of the second product projection over a rational point is the first factor. -/
def productSecondPointFibreIso (x : X.points) :
    (pullback (pullback.snd H.toSpec X.toSpec) x.val : Scheme) ≅ H.scheme :=
  pullbackLeftPullbackSndIso H.toSpec X.toSpec x.val ≪≫
    pullback.congrHom rfl x.property ≪≫ asIso (pullback.fst H.toSpec (𝟙 _))

/-- The second-product fibre isomorphism is the first projection of the product. -/
theorem productSecondPointFibreIso_hom (x : X.points) :
    (productSecondPointFibreIso H X x).hom =
      pullback.fst (pullback.snd H.toSpec X.toSpec) x.val ≫
        pullback.fst H.toSpec X.toSpec := by
  simp [productSecondPointFibreIso]

variable [IsAlgClosed K] [IrreducibleSpace H.scheme] [IrreducibleSpace X.scheme]

/-- The scheme-theoretic fibre of the first product projection at a rational point
is homeomorphic to the second factor. -/
def productFirstFibreHomeomorph (h : H.points) :
    (CartesianMonoidalCategory.fst H.toOver X.toOver).left.fiber (H.pointMap h) ≃ₜ X.scheme :=
  (pointPullbackHomeomorph (Y := productVariety H X)
    (CartesianMonoidalCategory.fst H.toOver X.toOver) h).symm.trans
      (productFirstPointFibreIso H X h).hom.homeomorph

/-- The scheme-theoretic fibre of the second product projection at a rational point
is homeomorphic to the first factor. -/
def productSecondFibreHomeomorph (x : X.points) :
    (CartesianMonoidalCategory.snd H.toOver X.toOver).left.fiber (X.pointMap x) ≃ₜ H.scheme :=
  (pointPullbackHomeomorph (Y := productVariety H X)
    (CartesianMonoidalCategory.snd H.toOver X.toOver) x).symm.trans
      (productSecondPointFibreIso H X x).hom.homeomorph

end

end GroupActions.Variety
