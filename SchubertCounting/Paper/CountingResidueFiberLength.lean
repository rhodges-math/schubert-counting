import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.TensorProduct.Finite

/-! # The dimensions and points of finite fibers -/

namespace Counting

open IsLocalRing TensorProduct

variable (k B : Type*) [Field k] [CommRing B] [Algebra k B] [Module.Finite k B]

/-- The length of a finite scheme as the sum of the dimensions of its local rings. -/
noncomputable def finiteSchemeLength : ℕ :=
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  ∑ p : PrimeSpectrum B, Module.finrank k (Localization.AtPrime p.asIdeal)

private theorem finite_atPrime_of_finite (p : PrimeSpectrum B) :
    Module.Finite k (Localization.AtPrime p.asIdeal) := by
  classical
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars k
  let f : (∀ q : PrimeSpectrum B, Localization.AtPrime q.asIdeal) →ₗ[k]
      Localization.AtPrime p.asIdeal := LinearMap.proj p
  have hf : Function.Surjective f := fun x => ⟨Function.update 0 p x, Function.update_self ..⟩
  apply Module.Finite.of_surjective (f.comp e.toLinearEquiv.toLinearMap)
  intro x
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨z, rfl⟩ := e.surjective y
  exact ⟨z, rfl⟩

/-- Total local length equals the dimension of the finite coordinate algebra. -/
theorem finiteSchemeLength_eq_finrank :
    finiteSchemeLength k B = Module.finrank k B := by
  classical
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let _ (p : PrimeSpectrum B) := finite_atPrime_of_finite k B p
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars k
  change (∑ p : PrimeSpectrum B, _) = _
  rw [← Module.finrank_pi_fintype]
  exact e.toLinearEquiv.finrank_eq.symm

variable [IsAlgClosed k]

/-- The primes of a finite algebra over an algebraically closed field are exactly its
points over that field, identified by their evaluation kernels. -/
noncomputable def finiteAlgebraPointEquivPrime :
    (B →ₐ[k] k) ≃ PrimeSpectrum B := by
  classical
  let f : (B →ₐ[k] k) → PrimeSpectrum B := fun a =>
    ⟨RingHom.ker a, RingHom.ker_isPrime a⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    ext x
    have ha : x - algebraMap k B (a x) ∈ RingHom.ker a := by
      change a (x - algebraMap k B (a x)) = 0
      simp
    have hker : RingHom.ker a = RingHom.ker b := congrArg PrimeSpectrum.asIdeal h
    rw [hker] at ha
    change b (x - algebraMap k B (a x)) = 0 at ha
    rw [map_sub, b.commutes, Algebra.algebraMap_self, RingHom.id_apply] at ha
    exact (sub_eq_zero.mp ha).symm
  · intro p
    let A := B ⧸ p.asIdeal
    let e : k ≃ₐ[k] A := AlgEquiv.ofBijective (Algebra.ofId k A)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k p.asIdeal), ?_⟩
    apply PrimeSpectrum.ext
    ext x
    change e.symm (Ideal.Quotient.mk p.asIdeal x) = 0 ↔ x ∈ p.asIdeal
    rw [← map_zero e.symm, e.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- On a reduced finite scheme over an algebraically closed field, length counts points
without multiplicity. -/
theorem finite_reduced_points_card [IsReduced B] :
    Nat.card (B →ₐ[k] k) = finiteSchemeLength k B := by
  classical
  let _ : IsArtinianRing B := IsArtinianRing.of_finite k B
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  have hp (p : PrimeSpectrum B) : Module.finrank k (Localization.AtPrime p.asIdeal) = 1 := by
    let L := Localization.AtPrime p.asIdeal
    let _ : Module.Finite k L := finite_atPrime_of_finite k B p
    let _ : IsArtinianRing L := IsArtinianRing.of_finite k L
    let _ : Field L := (IsArtinianRing.isField_of_isReduced_of_isLocalRing L).toField
    let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  rw [Nat.card_congr (finiteAlgebraPointEquivPrime k B), Nat.card_eq_fintype_card]
  change _ = ∑ p : PrimeSpectrum B, _
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id]

variable {R K C : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
  [CommRing C] [Algebra R C] [Module.Free R C] [Module.Finite R C]

end Counting
