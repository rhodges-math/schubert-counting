module

public import Mathlib.RingTheory.ZariskisMainTheorem
public import SchubertCounting.Paper.CountingResidueHenselian
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-! # Finite local rings at isolated points of the special fiber -/

@[expose] public section

namespace Counting

open IsLocalRing Polynomial
open scoped Polynomial

variable {R C L : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [CommRing C] [Algebra R C]

omit [IsLocalRing R] [IsDomain R] in
private theorem unit_root_product (a : C) (s : Multiset R) (hs : ∀ r ∈ s, IsUnit r) :
    ∃ (u : Rˣ) (b : C),
      (s.map fun r => a - algebraMap R C r).prod = algebraMap R C (u : R) + a * b := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | cons r s ih =>
    obtain ⟨u, b, hb⟩ := ih fun j hj => hs j (Multiset.mem_cons_of_mem hj)
    obtain ⟨w, hw⟩ := hs r (Multiset.mem_cons_self _ _)
    refine ⟨-w * u, algebraMap R C (u : R) + (a - algebraMap R C r) * b, ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, hb, Units.val_mul, Units.val_neg,
      hw, map_mul, map_neg]
    ring

/-- In an integral algebra over a local domain where monic polynomials split, the inverse
of an element outside a prime over the maximal ideal belongs to the image of the algebra. -/
theorem inverse_in_integral_image [Algebra.IsIntegral R C] [CommRing L]
    (split : ∀ q : R[X], q.Monic → q.Splits)
    (p : Ideal C) (hp : maximalIdeal R ≤ p.comap (algebraMap R C))
    (φ : C →+* L) (hUnit : ∀ a ∉ p, IsUnit (φ a)) {a : C} (ha : a ∉ p) :
    ∃ b : C, φ (a * b) = 1 := by
  classical
  obtain ⟨q, hq, hqa⟩ := Algebra.IsIntegral.isIntegral (R := R) a
  let g := fun r : R => a - algebraMap R C r
  let s₀ := q.roots.filter fun r => r ∈ maximalIdeal R
  let s₁ := q.roots.filter fun r => r ∉ maximalIdeal R
  have hs : s₀ + s₁ = q.roots := Multiset.filter_add_not _ _
  have hProd : aeval a q = (q.roots.map g).prod := by
    conv_lhs => rw [(split q hq).eq_prod_roots_of_monic hq]
    simp [g, aeval_def, eval₂_multiset_prod]
  change aeval a q = 0 at hqa
  rw [← hs, Multiset.map_add, Multiset.prod_add, hqa] at hProd
  have hZ : φ (s₀.map g).prod * φ (s₁.map g).prod = 0 := by
    rw [← map_mul, ← hProd, map_zero]
  have hU : IsUnit (φ (s₀.map g).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    apply (IsUnit.submonoid L).multiset_prod_mem
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    change IsUnit (φ (g r))
    apply hUnit
    intro h
    exact ha (by simpa [g] using p.add_mem h (hp (Multiset.of_mem_filter hr)))
  have hZ' := hU.mul_right_eq_zero.mp hZ
  obtain ⟨u, b, hb⟩ := unit_root_product a s₁ fun r hr => by
    simpa only [mem_maximalIdeal, mem_nonunits_iff, not_not] using Multiset.of_mem_filter hr
  have hSum : φ (algebraMap R C (u : R)) + φ a * φ b = 0 := by
    simpa only [g, hb, map_add, map_mul] using hZ'
  have hb' : φ a * φ b = -φ (algebraMap R C (u : R)) := eq_neg_of_add_eq_zero_right hSum
  refine ⟨-(algebraMap R C (↑u⁻¹) * b), ?_⟩
  calc
    φ (a * -(algebraMap R C (↑u⁻¹) * b)) =
        -(φ (algebraMap R C (↑u⁻¹)) * (φ a * φ b)) := by
      simp only [map_mul, map_neg, mul_neg, mul_left_comm]
    _ = 1 := by
      rw [hb', mul_neg, neg_neg, ← map_mul, ← map_mul]
      simp

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

/-- The local ring of a finite type algebra at a quasi-finite point over the residue field
is finite over the valuation ring. -/
theorem valuation_localization_finite {B : Type*} [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] (p : Ideal B) [p.IsPrime] [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : maximalIdeal O ≤ p.comap (algebraMap O B)) :
    Module.Finite O (Localization.AtPrime p) := by
  obtain ⟨A, hA, s, hs, hAway⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := O) p
  let _ : Module.Finite O A := ⟨(Submodule.fg_top _).mpr hA⟩
  let L := Localization.AtPrime p
  let φ := (algebraMap B L).comp A.val.toRingHom
  let q := p.comap A.val.toRingHom
  have hq : maximalIdeal O ≤ q.comap (algebraMap O A) := hp
  have hUnit (a : A) (ha : a ∉ q) : IsUnit (φ a) :=
    IsLocalization.map_units (M := p.primeCompl) L ⟨(a : B), ha⟩
  have hInv {a : A} (ha : a ∉ q) : ∃ b : A, φ (a * b) = 1 :=
    inverse_in_integral_image (valuation_monic_splits v) q hq φ hUnit ha
  have hRange (z : B) : ∃ a : A, φ a = algebraMap B L z := by
    obtain ⟨a, n, han⟩ := (Localization.awayMap_surjective_iff.mp hAway.2) z
    obtain ⟨t, ht⟩ := hInv (a := s) hs
    have hts : φ t * φ s = 1 := by rwa [map_mul, mul_comm] at ht
    have han' : φ a = φ s ^ n * algebraMap B L z := by
      simpa only [φ, RingHom.comp_apply, map_mul, map_pow] using
        congrArg (algebraMap B L) han
    refine ⟨t ^ n * a, ?_⟩
    rw [map_mul, map_pow, han', ← mul_assoc, ← mul_pow, hts, one_pow, one_mul]
  have hSurj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj p.primeCompl z
    obtain ⟨a', ha'⟩ := hRange a
    obtain ⟨b', hb'⟩ := hRange b
    have hb'P : b' ∉ q :=
      (IsLocalization.AtPrime.isUnit_to_map_iff L p (b' : B)).mp
        (hb' ▸ IsLocalization.map_units L b)
    obtain ⟨w, hw⟩ := hInv hb'P
    refine ⟨a' * w, ?_⟩
    rw [← ha', ← hb'] at hz
    rw [map_mul, ← hz, mul_assoc, ← map_mul, hw, mul_one]
  exact Module.Finite.of_surjective
    (((IsScalarTower.toAlgHom O B L).comp A.val).toLinearMap) hSurj

end Counting
