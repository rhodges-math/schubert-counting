module

public import SchubertCounting.FlagVarieties.Foundations.Schemes.SelectedChartSchemeStructure
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.RingHom.EssFiniteType

/-! # Finite-type geometry of the selected quotient scheme -/

@[expose] public section

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] (n d : ℕ)


/-- The finite affine cover makes the glued quotient-chart scheme quasi-compact. -/
instance selectedChartScheme_compactSpace : CompactSpace (selectedChartScheme R n d) := by
  let C := (selectedChartGlueData R n d).openCover
  let : Finite C.I₀ := inferInstanceAs (Finite (ULift.{u} (Fin d ↪ Fin n)))
  let : ∀ a, CompactSpace (C.X a) := fun _ =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (MvPolynomial (Fin d × Fin (n-d)) R))))
  exact C.compactSpace

/-- The structure morphism of the glued quotient-chart scheme is quasi-compact. -/
instance selectedChartSchemeToSpec_quasiCompact :
    QuasiCompact (selectedChartSchemeToSpec R n d) := inferInstance


end FlagVarieties.Foundations.QuotientCharts
