module

public import SchubertCounting.GroupActions.Varieties.Morphisms
public import SchubertCounting.GroupActions.Varieties.SmoothTangent

/-! # Tangent spaces and maps of varieties

The tangent carrier at a rational point is the ground-field dual of the stalk
cotangent quotient. Variety morphisms induce the tangent maps of their underlying schemes.
-/

@[expose] public section

namespace GroupActions.Variety

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {K : Type u} [Field K]

/-- The tangent space of a variety at a rational point. -/
def tangentSpace (X : Variety K) (p : X.points) : Type u :=
  @tangentSpaceOver K inferInstance X.scheme ⟨X.toSpec⟩ (X.pointMap p)

/-- Tangent vectors form a ground-field vector space. -/
instance tangentSpaceAddCommGroup (X : Variety K) (p : X.points) :
    AddCommGroup (X.tangentSpace p) := by
  unfold tangentSpace
  infer_instance

/-- The ground field acts on tangent vectors. -/
instance tangentSpaceModule (X : Variety K) (p : X.points) :
    Module K (X.tangentSpace p) := by
  unfold tangentSpace
  infer_instance

/-- Equal rational points have canonically identified tangent spaces. -/
def tangentSpaceCongr {X : Variety K} {p q : X.points} (h : p = q) :
    X.tangentSpace p ≃ₗ[K] X.tangentSpace q := by
  subst q
  exact LinearEquiv.refl K _

/-- A morphism of varieties over `K` commutes with the structure morphisms to `Spec K`. -/
theorem morphismIsOver {X Y : Variety K} (f : X.toOver ⟶ Y.toOver) :
    @HomIsOver Scheme inferInstance X.scheme Y.scheme f.left (Spec (.of K))
      ⟨X.toSpec⟩ ⟨Y.toSpec⟩ :=
  @HomIsOver.mk Scheme inferInstance X.scheme Y.scheme f.left (Spec (.of K))
    ⟨X.toSpec⟩ ⟨Y.toSpec⟩ (Over.w f)

/-- The tangent map induced by a morphism of varieties. -/
def tangentMap {X Y : Variety K} (f : X.toOver ⟶ Y.toOver) (p : X.points) :
    X.tangentSpace p →ₗ[K] Y.tangentSpace (mapPoints f p) :=
  @tangentMapOver K inferInstance X.scheme Y.scheme ⟨X.toSpec⟩ ⟨Y.toSpec⟩
    f.left (morphismIsOver f) (X.pointMap p)

/-- The chain rule for morphisms of varieties. -/
theorem tangentMap_comp {X Y Z : Variety K} (f : X.toOver ⟶ Y.toOver)
    (g : Y.toOver ⟶ Z.toOver) (p : X.points) :
    tangentMap (f ≫ g) p = (tangentMap g (mapPoints f p)).comp (tangentMap f p) := by
  exact @tangentMapOver_comp K inferInstance X.scheme Y.scheme ⟨X.toSpec⟩ ⟨Y.toSpec⟩
    Z.scheme ⟨Z.toSpec⟩ f.left g.left (morphismIsOver f) (morphismIsOver g) (X.pointMap p)

/-- An open immersion induces an isomorphism on tangent vectors at a rational point. -/
theorem tangentMap_bijective_of_isOpenImmersion {X Y : Variety K}
    (f : X.toOver ⟶ Y.toOver) [IsOpenImmersion f.left] (p : X.points) :
    Function.Bijective (tangentMap f p) := by
  exact ⟨@tangentMapOver_injective K inferInstance X.scheme Y.scheme ⟨X.toSpec⟩ ⟨Y.toSpec⟩
    f.left (morphismIsOver f) inferInstance (X.pointMap p),
    @tangentMapOver_surjective K inferInstance X.scheme Y.scheme ⟨X.toSpec⟩ ⟨Y.toSpec⟩
      f.left (morphismIsOver f) inferInstance p.1 p.2⟩

end

end GroupActions.Variety
