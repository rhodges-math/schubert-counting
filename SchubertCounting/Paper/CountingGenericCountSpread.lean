module

public import SchubertCounting.GroupActions.Varieties.Constructible
public import SchubertCounting.FlagVarieties.Foundations.Schemes.AffinePointAlgebraHom
public import SchubertCounting.SchubertIntersections.ForMathlib.ClosedPointImage
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.RingHom.FinitePresentation

/-! # Specialization of existence in finite-type affine families -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open FlagVarieties.Foundations.QuotientCharts

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]

private theorem affineProjection_locallyOfFiniteType :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  simpa [RingHom.finiteType_algebraMap]

/-- A point over an algebraically closed field lifts to a finite-type affine
scheme precisely when its underlying point belongs to the scheme image. -/
theorem finiteType_affine_point_lift_iff {K : Type u} [Field K] [IsAlgClosed K] [Algebra A K] :
    Nonempty (B →ₐ[A] K) ↔
      PrimeSpectrum.comap (algebraMap A K) (IsLocalRing.closedPoint K) ∈
        Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let y := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let t : (Spec (CommRingCat.of K) : Scheme) := IsLocalRing.closedPoint K
  change Nonempty (B →ₐ[A] K) ↔ y t ∈ Set.range f
  constructor
  · rintro ⟨φ⟩
    let g := Spec.map (CommRingCat.ofHom φ.toRingHom)
    have hg : g ≫ f = y := by
      change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A B)) = _
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext φ.commutes)
    exact ⟨g t, (congrArg (fun e : Spec (.of K) ⟶ Spec (.of A) => e t) hg)⟩
  · intro hy
    have hf : LocallyOfFiniteType f := affineProjection_locallyOfFiniteType
    let q : pullback f y ⟶ Spec (.of K) := pullback.snd f y
    have hq : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.snd f y))
    have ht : t ∈ Set.range q := by
      change t ∈ Set.range (pullback.snd f y)
      rw [Scheme.Pullback.range_snd]
      exact hy
    obtain ⟨j, hj, -⟩ := exists_point_lift_of_mem_range q (𝟙 _) q (Category.comp_id _) (𝟙 _)
      (Category.id_comp _) ht
    let g := j ≫ pullback.fst f y
    have hg : g ≫ f = y := by
      change (j ≫ pullback.fst f y) ≫ f = y
      rw [Category.assoc, pullback.condition, ← Category.assoc,
          show j ≫ pullback.snd f y = 𝟙 _ from hj,
        Category.id_comp]
    exact ⟨affinePointAlgebraHom A g hg⟩

variable [IsDomain A] [IsNoetherianRing A]

omit [IsDomain A] in
private theorem affineProjection_constructible :
    IsConstructible (Set.range (PrimeSpectrum.comap (algebraMap A B))) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hf : LocallyOfFiniteType f := affineProjection_locallyOfFiniteType
  change IsConstructible (Set.range f)
  simpa only [Set.image_univ] using f.isConstructible_image IsConstructible.univ

omit [IsNoetherianRing A] in
private theorem affine_genericPoint_of_injective {K : Type u} [Field K] [Algebra A K]
    (h : Function.Injective (algebraMap A K)) :
    PrimeSpectrum.comap (algebraMap A K) (IsLocalRing.closedPoint K) = ⊥ := by
  ext x
  change algebraMap A K x ∈ IsLocalRing.maximalIdeal K ↔ x ∈ (⊥ : Ideal A)
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Ideal.mem_bot]
  exact map_eq_zero_iff _ h

/-- For a finite-type algebra over a Noetherian domain, solvability over an
algebraically closed field above any point of some nonempty principal open
agrees with solvability over the geometric generic point. The generic field
may be any algebraically closed field into which the base injects. -/
theorem finiteType_solvable_on_principalOpen
    {L : Type u} [Field L] [IsAlgClosed L] [Algebra A L]
    (hL : Function.Injective (algebraMap A L)) :
    ∃ d : A, d ≠ 0 ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
        algebraMap A K d ≠ 0 → (Nonempty (B →ₐ[A] K) ↔ Nonempty (B →ₐ[A] L)) := by
  classical
  let image := Set.range (PrimeSpectrum.comap (algebraMap A B))
  let η : PrimeSpectrum A := ⊥
  let S := {x : PrimeSpectrum A | x ∈ image ↔ η ∈ image}
  have hConstructible : IsConstructible image := affineProjection_constructible
  have hS : IsConstructible S := by
    by_cases h : η ∈ image
    · have e : S = image := by
        ext x
        change (x ∈ image ↔ η ∈ image) ↔ x ∈ image
        simp [h]
      rw [e]
      exact hConstructible
    · have e : S = imageᶜ := by
        ext x
        change (x ∈ image ↔ η ∈ image) ↔ x ∉ image
        simp [h]
      rw [e]
      exact hConstructible.compl
  have hη : Dense ({η} : Set (PrimeSpectrum A)) := by
    rw [dense_iff_closure_eq, PrimeSpectrum.closure_singleton]
    change PrimeSpectrum.zeroLocus ((⊥ : Ideal A) : Set A) = Set.univ
    simp
  have hDense : Dense S := hη.mono (Set.singleton_subset_iff.mpr Iff.rfl)
  obtain ⟨U, hU, ⟨x, hx⟩, hUS⟩ := GroupActions.exists_open_subset hS hDense
  obtain ⟨_, ⟨d, rfl⟩, hxd, hdU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hU
  have hd : d ≠ 0 := fun e => (PrimeSpectrum.mem_basicOpen d x).mp hxd (e.symm ▸ x.asIdeal.zero_mem)
  refine ⟨d, hd, fun K _ _ _ hK => ?_⟩
  let xK := PrimeSpectrum.comap (algebraMap A K) (IsLocalRing.closedPoint K)
  have hxK : xK ∈ PrimeSpectrum.basicOpen d := by
    apply (PrimeSpectrum.mem_basicOpen d xK).mpr
    change algebraMap A K d ∉ IsLocalRing.maximalIdeal K
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  have hiff : xK ∈ image ↔ η ∈ image := hUS (hdU hxK)
  have hL' : PrimeSpectrum.comap (algebraMap A L) (IsLocalRing.closedPoint L) = η :=
    affine_genericPoint_of_injective hL
  rw [finiteType_affine_point_lift_iff (A := A) (B := B) (K := K),
    finiteType_affine_point_lift_iff (A := A) (B := B) (K := L), hL']
  exact hiff

end Counting

