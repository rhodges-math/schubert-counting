module

public import SchubertCounting.Paper.CountingCotangentSchemeCoordinates
public import SchubertCounting.Paper.CountingCotangentFiniteType
public import Mathlib.RingTheory.Smooth.Field

/-! # Dimension of an isotropic subvariety of the cotangent scheme -/

@[expose] public section

open AlgebraicGeometry CategoryTheory KaehlerDifferential GroupActions

namespace Counting

noncomputable section

universe u

private theorem exists_smooth_basicOpen {k R : Type u} [Field k] [PerfectField k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (V : TopologicalSpace.Opens (PrimeSpectrum R)) (hV : (V : Set (PrimeSpectrum R)).Nonempty) :
    ∃ s : R, s ≠ 0 ∧
      (↑(PrimeSpectrum.basicOpen s) : Set (PrimeSpectrum R)) ⊆ V ∧
      Algebra.Smooth k (Localization.Away s) := by
  have : Algebra.FinitePresentation k R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let p : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hp : IsGenericPoint p Set.univ := by
    rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  obtain ⟨z, hz⟩ := hV
  have hpV := (hp.specializes (Set.mem_univ z)).mem_open V.2 hz
  have hCompl : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
    ext a
    simp [Ideal.mem_primeCompl_iff]
  have : IsLocalization (⊥ : Ideal R).primeCompl (FractionRing R) := by
    rw [hCompl]
    infer_instance
  have : Algebra.EssFiniteType R (FractionRing R) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors R)
  have : Algebra.EssFiniteType k (FractionRing R) := Algebra.EssFiniteType.comp k R _
  let e := (IsLocalization.algEquiv (⊥ : Ideal R).primeCompl
    (Localization.AtPrime (⊥ : Ideal R)) (FractionRing R)).restrictScalars k
  have hpS : p ∈ Algebra.smoothLocus k R :=
    (Algebra.FormallySmooth.iff_of_equiv e).mpr inferInstance
  let W : TopologicalSpace.Opens (PrimeSpectrum R) :=
    ⟨(V : Set (PrimeSpectrum R)) ∩ Algebra.smoothLocus k R, V.2.inter Algebra.isOpen_smoothLocus⟩
  obtain ⟨_, ⟨s, rfl⟩, hs, hsub⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens
      (show p ∈ W from ⟨hpV, hpS⟩)
  exact ⟨s, by simpa [p, PrimeSpectrum.mem_basicOpen] using hs, fun _ ht => (hsub ht).1,
    Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp (fun _ ht => (hsub ht).2)⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f]

/-- Vanishing of the canonical one-form on rational tangents of the subvariety
inside an ambient open, evaluated in the exact affine charts of the cotangent scheme. -/
def CotangentCanonicalFormVanishesOn (Z : Set (cotangentScheme f))
    (U : (cotangentScheme f).Opens) : Prop :=
  ∀ (i : X.directedAffineCover.I₀) (m : ℕ) (x : ULift.{u} (Fin m) → cotangentOpenRing i)
    (b : CotangentOpenBasis f i (ULift.{u} (Fin m))),
    letI := cotangentOpenAlgebra f i
    ∀ (_ : ∀ j, b j = D k (cotangentOpenRing i) (x j))
      (I : Ideal (MvPolynomial (ULift.{u} (Fin m)) (cotangentOpenRing i))) [I.IsPrime],
      (cotangentPolynomialInclusion f i b) ⁻¹' Z = PrimeSpectrum.zeroLocus (I : Set _) →
      ∀ (s : MvPolynomial (ULift.{u} (Fin m)) (cotangentOpenRing i) ⧸ I)
        [Algebra.Smooth k (Localization.Away s)],
        (∀ q ∈ PrimeSpectrum.basicOpen s, cotangentPolynomialInclusion f i b
          (PrimeSpectrum.comap (Ideal.Quotient.mk I) q) ∈ U) →
        ∀ (p : Localization.Away s →ₐ[k] k)
          (d : @tangentSpaceOver k inferInstance (Spec (.of (Localization.Away s)))
            (affineSpecOver k (Localization.Away s)) (AlgHom.kernelPoint p)),
          ∑ j, p (algebraMap (MvPolynomial (ULift.{u} (Fin m)) (cotangentOpenRing i))
            (Localization.Away s) (MvPolynomial.X j)) *
            PointAlgebra.algEquivSelf p
              (affineTangentEquivDerivation p d
                (algebraMap (cotangentOpenRing i) (Localization.Away s) (x j))) = 0

/-- A closed irreducible subvariety of the cotangent scheme on which the
canonical one-form vanishes over a nonempty open has dimension at most that of
the smooth base. -/
theorem cotangent_dimension_of_global_vanishing [IsAlgClosed k] [IsIntegral X]
    (Z : Set (cotangentScheme f)) (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    (U : (cotangentScheme f).Opens) (hU : (Z ∩ U).Nonempty)
    (hθ : CotangentCanonicalFormVanishesOn f Z U) :
    topologicalKrullDim Z ≤ topologicalKrullDim X := by
  obtain ⟨z, hz⟩ := hU
  obtain ⟨i, hd, m, x, b, hzChart, hb⟩ := exists_cotangentPolynomialChart f z
  let := cotangentOpenAlgebra f i
  have : IsDomain (cotangentOpenRing i) := hd
  have := cotangentOpenAlgebra_smooth f i
  let P := MvPolynomial (ULift.{u} (Fin m)) (cotangentOpenRing i)
  let chart : Spec (.of P) ⟶ cotangentScheme f := cotangentPolynomialInclusion f i b
  have hine : (Z ∩ Set.range chart).Nonempty := ⟨z, hz.1, hzChart⟩
  have hirr := hZ.preimage chart.isOpenEmbedding hine
  have hcl := hZc.preimage chart.continuous
  let I : Ideal P := PrimeSpectrum.vanishingIdeal (chart ⁻¹' Z)
  have : I.IsPrime := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hirr
  have hI : chart ⁻¹' Z = PrimeSpectrum.zeroLocus (I : Set P) := by
    exact hcl.closure_eq.symm.trans (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).symm
  let q : Spec (.of (P ⧸ I)) ⟶ Spec (.of P) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hqRange : Set.range q = PrimeSpectrum.zeroLocus (I : Set P) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  let V := (q ≫ chart) ⁻¹ᵁ U
  obtain ⟨w, hw⟩ := hzChart
  have hwI : w ∈ PrimeSpectrum.zeroLocus (I : Set P) := by
    rw [← hI]
    change chart w ∈ Z
    rw [hw]
    exact hz.1
  obtain ⟨v, hv⟩ := hqRange.symm ▸ hwI
  have hvU : v ∈ V := by
    change chart (q v) ∈ U
    rw [hv, hw]
    exact hz.2
  obtain ⟨s, hs, hsU, hsm⟩ := exists_smooth_basicOpen (k := k) V ⟨v, hvU⟩
  have : Algebra.Smooth k (Localization.Away s) := hsm
  have hloc (y : PrimeSpectrum (P ⧸ I)) (hy : y ∈ PrimeSpectrum.basicOpen s) :
      chart (PrimeSpectrum.comap (Ideal.Quotient.mk I) y) ∈ U :=
    hsU hy
  refine @cotangent_dimension_of_scheme_chart k _ _ X (cotangentScheme f)
    (cotangentProjection f ≫ f) inferInstance (cotangentOpenRing i) (ULift.{u} (Fin m))
    inferInstance hd (cotangentOpenAlgebra f i) inferInstance inferInstance
    (cotangentBaseInclusion i) (instIsOpenImmersionCotangentBaseInclusion i)
    chart inferInstance Z hZ hZc hine I inferInstance hI x b hb s hs hsm ?_
  intro p d
  simpa only [LinearEquiv.apply_symm_apply] using
    hθ i m x b hb I hI s hloc p ((affineTangentEquivDerivation p).symm d)

end

end Counting
