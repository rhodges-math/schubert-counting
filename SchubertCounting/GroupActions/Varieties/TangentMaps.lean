import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.TangentSpace.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import SchubertCounting.GroupActions.Varieties.PointCotangent

/-! # Tangent maps over the ground field

The stalk cotangent space is the quotient of its maximal ideal by its square.
A morphism over the ground field induces a linear map on these quotients. Its dual is
the tangent map at a rational point. A preimmersion has an injective tangent map.
-/

namespace GroupActions

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {K : Type u} [CommRing K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]

/-- The stalk map of a morphism over the ground ring respects the ground-ring action. -/
def stalkMapAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (x : X) :
    Y.presheaf.stalk (f x) →ₐ[K] X.presheaf.stalk x := by
  refine { (f.stalkMap x).hom with commutes' := ?_ }
  intro c
  have h : CommRingCat.ofHom (algebraMap K (Y.presheaf.stalk (f x))) ≫ f.stalkMap x =
      CommRingCat.ofHom (algebraMap K (X.presheaf.stalk x)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Y.fromSpecStalk_comp_over (k := K), ← Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, comp_over,
      X.fromSpecStalk_comp_over (k := K)]
  exact congrArg (fun g => g c) h

/-- The stalk algebra map evaluates by the usual stalk map. -/
@[simp]
theorem stalkMapAlgHom_apply (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (x : X)
    (a : Y.presheaf.stalk (f x)) : stalkMapAlgHom (K := K) f x a = f.stalkMap x a := rfl

/-- The ground-ring algebra map on stalks is a local ring homomorphism. -/
instance stalkMapAlgHom_isLocalHom (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (x : X) :
    IsLocalHom (stalkMapAlgHom (K := K) f x).toRingHom :=
  inferInstanceAs (IsLocalHom (f.stalkMap x).hom)

/-- The ground-ring linear map on stalk cotangent spaces. -/
def stalkCotangentMap (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (x : X) :
    TauCeti.AlgebraicGeometry.ZariskiCotangentSpace Y (f x) →ₗ[K]
      TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X x :=
  localCotangentMap (stalkMapAlgHom (K := K) f x)

/-- On a representative, the cotangent map applies the stalk map. -/
@[simp]
theorem stalkCotangentMap_toCotangent (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (x : X)
    (a : IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))) :
    stalkCotangentMap (K := K) f x (Ideal.toCotangent _ a) =
      Ideal.toCotangent _ ⟨f.stalkMap x a, map_nonunit (f.stalkMap x).hom a a.2⟩ := rfl

/-- The ground-field dual of the cotangent space, used at rational points. -/
abbrev tangentSpaceOver (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (x : X) :=
  Module.Dual K (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X x)

/-- The tangent map is dual to the map on stalk cotangent spaces. -/
def tangentMapOver (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (x : X) :
    tangentSpaceOver K X x →ₗ[K] tangentSpaceOver K Y (f x) :=
  (stalkCotangentMap (K := K) f x).dualMap

/-- A tangent map acts on a cotangent vector by precomposition. -/
@[simp]
theorem tangentMapOver_apply (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (x : X)
    (d : tangentSpaceOver K X x)
    (a : TauCeti.AlgebraicGeometry.ZariskiCotangentSpace Y (f x)) :
    tangentMapOver (K := K) f x d a = d (stalkCotangentMap (K := K) f x a) := rfl

/-- Surjectivity on stalks gives surjectivity on their cotangent quotients. -/
theorem stalkCotangentMap_surjective (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    [SurjectiveOnStalks f] (x : X) :
    Function.Surjective (stalkCotangentMap (K := K) f x) := by
  intro q
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ q
  obtain ⟨b, hb⟩ := f.stalkMap_surjective x a
  have hbmax : b ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)) := by
    rw [← IsLocalRing.maximalIdeal_comap (f.stalkMap x).hom]
    change f.stalkMap x b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)
    rwa [hb]
  refine ⟨Ideal.toCotangent _ ⟨b, hbmax⟩, ?_⟩
  rw [stalkCotangentMap_toCotangent]
  exact congrArg (Ideal.toCotangent _) (Subtype.ext hb)

/-- A preimmersion induces an injective map on tangent spaces over the ground field. -/
theorem tangentMapOver_injective (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    [IsPreimmersion f] (x : X) : Function.Injective (tangentMapOver (K := K) f x) :=
  LinearMap.dualMap_injective_of_surjective (stalkCotangentMap_surjective f x)

/-- The identity morphism induces the identity cotangent map. -/
@[simp]
theorem stalkCotangentMap_id (x : X) :
    stalkCotangentMap (K := K) (𝟙 X) x = LinearMap.id := by
  ext q
  change TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X x at q
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ q
  change stalkCotangentMap (K := K) (𝟙 X) x (Ideal.toCotangent _ a) =
    Ideal.toCotangent _ a
  calc
    _ = Ideal.toCotangent _
        ⟨(𝟙 X : X ⟶ X).stalkMap x a.val, map_nonunit _ _ a.2⟩ := rfl
    _ = _ := congrArg (Ideal.toCotangent _) (Subtype.ext
      (congrArg (fun h => h a.val) (Scheme.Hom.stalkMap_id X x)))

/-- Cotangent maps respect composition in the contravariant order. -/
theorem stalkCotangentMap_comp {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of K))] [g.IsOver (Spec (.of K))]
    (x : X) :
    stalkCotangentMap (K := K) (f ≫ g) x =
      (stalkCotangentMap (K := K) f x).comp (stalkCotangentMap (K := K) g (f x)) := by
  ext q
  change TauCeti.AlgebraicGeometry.ZariskiCotangentSpace Z (g (f x)) at q
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ q
  change stalkCotangentMap (K := K) (f ≫ g) x (Ideal.toCotangent _ a) =
    stalkCotangentMap (K := K) f x (stalkCotangentMap (K := K) g (f x)
      (Ideal.toCotangent _ a))
  calc
    _ = Ideal.toCotangent _
        ⟨(f ≫ g).stalkMap x a.val, map_nonunit _ _ a.2⟩ := rfl
    _ = Ideal.toCotangent _
        ⟨f.stalkMap x (g.stalkMap (f x) a.val), map_nonunit _ _ (map_nonunit _ _ a.2)⟩ := by
      apply congrArg (Ideal.toCotangent _)
      apply Subtype.ext
      exact congrArg (fun h => h a.val) (Scheme.Hom.stalkMap_comp f g x)
    _ = _ := rfl

/-- The tangent map of the identity is the identity. -/
@[simp]
theorem tangentMapOver_id (x : X) :
    tangentMapOver (K := K) (𝟙 X) x = LinearMap.id := by
  ext d a
  change d (stalkCotangentMap (K := K) (𝟙 X) x a) = d a
  rw [stalkCotangentMap_id]
  rfl

/-- The chain rule for tangent maps over the ground field. -/
theorem tangentMapOver_comp {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of K))] [g.IsOver (Spec (.of K))]
    (x : X) :
    tangentMapOver (K := K) (f ≫ g) x =
      (tangentMapOver (K := K) g (f x)).comp (tangentMapOver (K := K) f x) := by
  ext d a
  change d (stalkCotangentMap (K := K) (f ≫ g) x a) =
    d (stalkCotangentMap (K := K) f x (stalkCotangentMap (K := K) g (f x) a))
  rw [stalkCotangentMap_comp]
  rfl

end

end GroupActions
