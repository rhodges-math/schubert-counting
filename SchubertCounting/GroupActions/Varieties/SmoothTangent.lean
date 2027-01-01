module

public import SchubertCounting.GroupActions.Varieties.RationalTangent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smooth morphisms and tangent rank

Formal smoothness of a smooth morphism's stalk map lifts tangent vectors at rational
points. A smooth projection followed by a preimmersion therefore has tangent rank equal
to the tangent dimension of the intermediate scheme.
-/

@[expose] public section

namespace GroupActions

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [Z.Over (Spec (.of K))]

/-- A smooth morphism is surjective on tangent vectors at every rational point. -/
theorem tangentMapOver_surjective (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [Smooth f]
    (p : Spec (.of K) ⟶ X) (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) :
    Function.Surjective (tangentMapOver (K := K) f (p (IsLocalRing.closedPoint K))) := by
  have hf : (f.stalkMap (p (IsLocalRing.closedPoint K))).hom.FormallySmooth := by
    apply (Scheme.Hom.mem_smoothLocus).mp
    rw [f.smoothLocus_eq_top]
    trivial
  exact localCotangentMap_dual_surjective
    (stalkMapAlgHom (K := K) f (p (IsLocalRing.closedPoint K))) (rationalStalkPoint p hp) hf

/-- A smooth projection followed by a preimmersion has the intermediate tangent dimension. -/
theorem finrank_range_tangentMapOver_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of K))] [g.IsOver (Spec (.of K))] [Smooth f] [IsPreimmersion g]
    (p : Spec (.of K) ⟶ X) (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) :
    Module.finrank K (LinearMap.range
      (tangentMapOver (K := K) (f ≫ g) (p (IsLocalRing.closedPoint K)))) =
      Module.finrank K (tangentSpaceOver K Y (f (p (IsLocalRing.closedPoint K)))) := by
  let x := p (IsLocalRing.closedPoint K)
  have hq : LinearMap.range (tangentMapOver (K := K) f x) = ⊤ :=
    LinearMap.range_eq_top.mpr (tangentMapOver_surjective f p hp)
  calc
    _ = Module.finrank K (LinearMap.range
        ((tangentMapOver (K := K) g (f x)).comp (tangentMapOver (K := K) f x))) :=
      congrArg (fun h => Module.finrank K (LinearMap.range h)) (tangentMapOver_comp f g x)
    _ = Module.finrank K (LinearMap.range (tangentMapOver (K := K) g (f x))) := by
      rw [LinearMap.range_comp_of_range_eq_top _ hq]
    _ = _ := LinearMap.finrank_range_of_inj (tangentMapOver_injective g (f x))

end

end GroupActions
