module

public import SchubertCounting.GroupActions.Varieties.PointCotangent
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import SchubertCounting.Paper.CountingResidueFiberLength

/-! # Reducedness from first-order rigidity of finite algebras -/

@[expose] public section

namespace Counting

open GroupActions

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem pointIdeal_idempotent_of_unique_lift (f : A →ₐ[K] K)
    (h : Subsingleton {g : A →ₐ[K] DualNumber K //
      (TrivSqZeroExt.fstHom K K K).comp g = f}) : IsIdempotentElem (pointIdeal f) := by
  let e : Derivation K A (PointAlgebra f) ≃
      {g : A →ₐ[K] DualNumber K // (TrivSqZeroExt.fstHom K K K).comp g = f} :=
    TauCeti.derivationToTrivSqZeroExtEquivLift K A (PointAlgebra f) (M := PointAlgebra f)
  let _ : Subsingleton {g : A →ₐ[K] DualNumber K //
      (TrivSqZeroExt.fstHom K K K).comp g = f} := h
  have hd : Subsingleton (Module.Dual K (pointIdeal f).Cotangent) :=
    ⟨fun x y => (pointCotangentEquivDerivation f).injective <|
      e.injective (Subsingleton.elim _ _)⟩
  exact (pointIdeal f).cotangent_subsingleton_iff.mp ((Module.subsingleton_dual_iff K).mp hd)

/-- A finite algebra over an algebraically closed field is reduced if every
rational point has a unique lift to the dual numbers. -/
theorem finite_isReduced_of_unique_dual_lifts [IsAlgClosed K] [Module.Finite K A]
    (h : ∀ f : A →ₐ[K] K, Subsingleton {g : A →ₐ[K] DualNumber K //
      (TrivSqZeroExt.fstHom K K K).comp g = f}) : IsReduced A := by
  let _ : IsArtinianRing A := IsArtinianRing.of_finite K A
  let _ : IsNoetherianRing A := IsNoetherianRing.of_finite K A
  apply isReduced_ofLocalizationMaximal A
  intro M hM
  let _ : M.IsMaximal := hM
  let S := Localization.AtPrime M
  let _ : IsNoetherianRing S := isNoetherianRing_of_surjective A S (algebraMap A S)
    (IsArtinianRing.localization_surjective M.primeCompl S)
  obtain ⟨f, hf⟩ := (finiteAlgebraPointEquivPrime K A).surjective ⟨M, inferInstance⟩
  have hker : pointIdeal f = M := congrArg PrimeSpectrum.asIdeal hf
  have hi := pointIdeal_idempotent_of_unique_lift f (h f)
  rw [hker] at hi
  have hI : IsIdempotentElem (M.map (algebraMap A S)) := by
    change M.map (algebraMap A S) * M.map (algebraMap A S) = M.map (algebraMap A S)
    rw [← Ideal.map_mul, hi.eq]
  rw [Localization.AtPrime.map_eq_maximalIdeal] at hI
  have hField : IsField S := IsLocalRing.subsingleton_cotangentSpace_iff.mp
    ((IsLocalRing.maximalIdeal S).cotangent_subsingleton_iff.mpr hI)
  let _ : Field S := hField.toField
  infer_instance

end Counting
