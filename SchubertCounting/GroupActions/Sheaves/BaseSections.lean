import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Limits

/-! # sheaf sections over the base ring

The module on an arbitrary open is obtained by restricting the coordinate-ring
module structure along the structure morphism. No new global instance is installed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace GroupActions.SheafSections

universe u

variable (K : Type u) [CommRing K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- The structure map from the base ring to functions on an open subset. -/
def baseToSections (U : X.Opens) : K →+* Γ(X, U) :=
  (X.presheaf.map U.leTop.op).hom.comp (Scheme.Modules.baseRingToGlobalSections K X)

/-- Pullback along a morphism over the base preserves the image of every base scalar. -/
theorem baseGlobal_natural {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (c : K) :
    f.appTop (Scheme.Modules.baseRingToGlobalSections K Y c) =
      Scheme.Modules.baseRingToGlobalSections K X c := by
  simp only [Scheme.Modules.baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, CategoryTheory.comp_over]

omit [X.Over (Spec (.of K))] in
/-- A ring of regular coefficients acts on a module sheaf through global functions. -/
def scalarSectionsFunctor (ρ : K →+* Γ(X, ⊤)) :
    X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} K) X := by
  let F : ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} K :=
    ModuleCat.restrictScalars ρ
  letI : CategoryTheory.Limits.PreservesLimitsOfSize.{u, u} F :=
    (ModuleCat.extendRestrictScalarsAdj ρ).rightAdjoint_preservesLimits
  let hF : (_root_.Opens.grothendieckTopology X).HasSheafCompose F :=
    CategoryTheory.hasSheafCompose_of_preservesLimitsOfSize (F := F) _
  let forget : X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} Γ(X, ⊤)) X :=
    SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (op ⊤)
      (CategoryTheory.Limits.initialOpOfTerminal CategoryTheory.Limits.isTerminalTop)
  exact forget ⋙ @CategoryTheory.sheafCompose _ _ _ _ _ _
    (_root_.Opens.grothendieckTopology X) F hF

/-- The module sheaf, with scalars restricted along the structure morphism. -/
def baseSectionsFunctor : X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} K) X :=
  scalarSectionsFunctor K X (Scheme.Modules.baseRingToGlobalSections K X)

/-- sections on an open, viewed by the canonical base-ring sheaf functor. -/
abbrev overBase (M : X.Modules) (U : X.Opens) : ModuleCat.{u} K :=
  ((baseSectionsFunctor K X).obj M).obj.obj (op U)

/-- restriction of sections, made linear over the base ring. -/
def restrictOverBase (M : X.Modules) {U V : X.Opens} (i : U ⟶ V) :
    overBase K X M V →ₗ[K] overBase K X M U :=
  (((baseSectionsFunctor K X).obj M).obj.map i.op).hom

end GroupActions.SheafSections
