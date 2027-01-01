module

public import SchubertCounting.Paper.CountingCotangentDenseOpen
public import SchubertCounting.Paper.CountingConormalChartDimension
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # Transport of the cotangent and conormal dimension bounds along open charts -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology KaehlerDifferential GroupActions

namespace Counting

universe u

variable {k : Type u} [Field k]

/-- Restrict an irreducible closed subvariety to a nonempty open chart. -/
theorem irreducible_dimension_eq_chart_preimage {X U : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (chart : U ⟶ X)
    [IsOpenImmersion chart] {Z : Set X} (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (hne : (Z ∩ Set.range chart).Nonempty) :
    topologicalKrullDim Z = topologicalKrullDim (chart ⁻¹' Z) := by
  let g : (chart ⁻¹' Z) → X := fun x => chart x.val
  have hg : IsEmbedding g := chart.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : Set.range g = Z ∩ Set.range chart := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.prop, ⟨y.val, rfl⟩⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨⟨y, hx⟩, rfl⟩
  let e := hg.toHomeomorph.trans (Homeomorph.setCongr hrange)
  exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType
    f hZ hZc chart.isOpenEmbedding.isOpen_range hne).symm.trans
      e.isHomeomorph.topologicalKrullDim_eq.symm

/-- The cotangent dimension bound for a subvariety of an scheme,
as checked in one nonempty affine cotangent chart. -/
theorem cotangent_dimension_of_scheme_chart [IsAlgClosed k] {X T : Scheme.{u}}
    (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    {A ι : Type u} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Fintype ι] (base : Spec (.of A) ⟶ X) [IsOpenImmersion base]
    (chart : Spec (.of (MvPolynomial ι A)) ⟶ T) [IsOpenImmersion chart]
    {Z : Set T} (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (hne : (Z ∩ Set.range chart).Nonempty)
    (I : Ideal (MvPolynomial ι A)) [I.IsPrime]
    (hI : chart ⁻¹' Z = PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι A)))
    (x : ι → A) (b : Module.Basis ι A Ω[A⁄k]) (hb : ∀ i, b i = D k A (x i))
    (s : MvPolynomial ι A ⧸ I) (hs : s ≠ 0) [Algebra.Smooth k (Localization.Away s)]
    (hθ : ∀ (p : Localization.Away s →ₐ[k] k)
      (d : Derivation k (Localization.Away s) (PointAlgebra p)),
      ∑ i, p (algebraMap (MvPolynomial ι A) (Localization.Away s) (MvPolynomial.X i)) *
        PointAlgebra.algEquivSelf p (d (algebraMap A (Localization.Away s) (x i))) = 0) :
    topologicalKrullDim Z ≤ topologicalKrullDim X := by
  have hd := cotangent_dimension_of_dense_smooth I x b hb s hs hθ
  rw [irreducible_dimension_eq_chart_preimage t chart hZ hZc hne, hI]
  refine hd.trans ?_
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact base.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le

end Counting
