module

public import SchubertCounting.Paper.CountingDeodharAffinePoints
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # A geometric-point criterion for a prescribed readback on a principal open -/

@[expose] public section

namespace Counting

noncomputable section

variable {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
/-- Restriction of the localization lift to the original algebra. -/
theorem awayLiftAlgHom_comp_toAlgHom (x : R) (ρ : R →ₐ[k] S) (hu : IsUnit (ρ x)) :
    (IsLocalization.Away.liftAlgHom (S := Localization.Away x) x hu).comp
      (IsScalarTower.toAlgHom k R (Localization.Away x)) = ρ :=
  AlgHom.ext (IsLocalization.Away.lift_eq x hu)

variable [IsDomain R] [IsDomain S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]

/-- On a principal open, geometric-point surjectivity and a regular readback that
agrees with the inverse on all geometric points give an algebra isomorphism. -/
theorem awayLiftAlgHom_bijective_of_readback (ρ : R →ₐ[k] S) (x : R)
    (hu : IsUnit (ρ x))
    (g : S →ₐ[k] Localization.Away x)
    (hLift : ∀ θ : R →ₐ[k] AlgebraicClosure k, IsUnit (θ x) → ∃ f : S →ₐ[k] AlgebraicClosure k,
        f.comp ρ = θ)
    (hRead : ∀ f : S →ₐ[k] AlgebraicClosure k,
      (f.comp (IsLocalization.Away.liftAlgHom x hu)).comp g = f) :
    Function.Bijective (IsLocalization.Away.liftAlgHom (S := Localization.Away x) x hu) := by
  let C := Localization.Away x
  let p : C →ₐ[k] S := IsLocalization.Away.liftAlgHom x hu
  let r := IsScalarTower.toAlgHom k R C
  have hComp : p.comp r = ρ := AlgHom.ext (IsLocalization.Away.lift_eq x hu)
  have hx : x ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact hu.ne_zero rfl
  let : IsDomain C := IsLocalization.Away.isDomain C hx
  constructor
  · intro y z h
    apply eq_of_all_algClosure_points (k := k)
    intro θ
    have hunit : IsUnit ((θ.comp r) x) := (IsLocalization.Away.algebraMap_isUnit x).map θ.toRingHom
    obtain ⟨f, hf⟩ := hLift (θ.comp r) hunit
    have hFactor : f.comp p = θ := by
      apply IsLocalization.algHom_ext (Submonoid.powers x)
      change (f.comp p).comp r = θ.comp r
      rw [AlgHom.comp_assoc, hComp, hf]
    exact (DFunLike.congr_fun hFactor y).symm.trans
      ((congrArg f h).trans (DFunLike.congr_fun hFactor z))
  · intro y
    refine ⟨g y, eq_of_all_algClosure_points (k := k) fun f => ?_⟩
    exact DFunLike.congr_fun (hRead f) y

end

end Counting
