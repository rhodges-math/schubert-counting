module

public import SchubertCounting.FlagVarieties.Foundations.Schemes.GlobalQuotientFlagClassification

/-! # Arbitrary pullback naturality of full flag classification -/

@[expose] public section

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] {X : Scheme.{u}} {n : ℕ}
  (b : X ⟶ Spec (CommRingCat.of R)) (F : QuotientFlagFamily X n)

/-- Classifying a quotient flag commutes with pullback along a scheme morphism. -/
theorem globalQuotientFlagMorphism_pullback {Y : Scheme.{u}} (g : Y ⟶ X) :
    g ≫ globalQuotientFlagMorphism R b F =
      globalQuotientFlagMorphism R (g ≫ b) (F.pullback g) := by
  apply globalQuotientFlagMorphism_unique R (g ≫ b) (F.pullback g)
    (g ≫ globalQuotientFlagMorphism R b F)
    (by rw [Category.assoc, globalQuotientFlagMorphism_toSpec])
    (fun j => coordinateQuotientComparisonPullback g (globalQuotientFlagMorphism R b F)
      (globalQuotientFlagUniversalIso R b F j))
  intro j
  exact CoordinateQuotient.comparisonPullback_source g
    (globalQuotientFlagMorphism R b F) (selectedFlagUniversalQuotient R n j) (F.quotient j)
    (globalQuotientFlagUniversalIso R b F j) (globalQuotientFlagUniversalIso_source R b F j)

end FlagVarieties.Foundations.QuotientCharts
