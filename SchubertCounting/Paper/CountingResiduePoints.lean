import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Integral points with prescribed reduction -/

namespace Counting

open IsLocalRing TensorProduct

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable {B : Type*} [CommRing B] [Algebra R B]

/-- Integral points whose reduction has a given kernel. -/
def ResiduePoints (p : Ideal B) :=
  {f : B →ₐ[R] R // RingHom.ker ((residue R).comp f.toRingHom) = p}

/-- Integral points on a local ring correspond to integral points of the algebra
whose reduction is the prime being localized at. -/
noncomputable def localizationPointsEquiv (p : Ideal B) [p.IsPrime] :
    (Localization.AtPrime p →ₐ[R] R) ≃ ResiduePoints R p := by
  let L := Localization.AtPrime p
  let j : B →ₐ[R] L := IsScalarTower.toAlgHom R B L
  let _ : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L p
  let restrict : (L →ₐ[R] R) → ResiduePoints R p := fun f => by
    let g := (residue R).comp f.toRingHom
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨r, rfl⟩ := residue_surjective y
      refine ⟨algebraMap R L r, ?_⟩
      simp [g]
    have hM : RingHom.ker g = maximalIdeal L :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g hg)
    refine ⟨f.comp j, ?_⟩
    change RingHom.ker (g.comp (algebraMap B L)) = p
    rw [← RingHom.comap_ker, hM]
    exact IsLocalization.AtPrime.under_maximalIdeal L p
  let hunit (f : ResiduePoints R p) (a : p.primeCompl) : IsUnit (f.val a) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro h
    have h' : (a : B) ∈ RingHom.ker ((residue R).comp f.val.toRingHom) := h
    rw [f.property] at h'
    exact a.property h'
  let lift (f : ResiduePoints R p) : L →ₐ[R] R := IsLocalization.liftAlgHom (hunit f)
  refine ⟨restrict, lift, ?_, ?_⟩
  · intro f
    apply IsLocalization.algHom_ext p.primeCompl
    ext x
    change IsLocalization.lift (hunit (restrict f)) (algebraMap B L x) = f (algebraMap B L x)
    rw [IsLocalization.lift_eq]
    rfl
  · intro f
    apply Subtype.ext
    ext x
    change IsLocalization.lift (hunit f) (algebraMap B L x) = f.val x
    rw [IsLocalization.lift_eq]
    rfl

/-- Fixing the reduction kernel of an integral point is equivalent to fixing its
evaluation map over the residue field. -/
def residueKernelPointsEquiv (t : B →ₐ[R] ResidueField R) :
    ResiduePoints R (RingHom.ker t) ≃
      {f : B →ₐ[R] R // (residue R).comp f.toRingHom = t.toRingHom} where
  toFun f := ⟨f.val, by
    ext b
    obtain ⟨r, hr⟩ := residue_surjective (t b)
    have hd : b - algebraMap R B r ∈ RingHom.ker t := by
      change t (b - algebraMap R B r) = 0
      rw [map_sub, t.commutes]
      exact sub_eq_zero.mpr hr.symm
    rw [← f.property] at hd
    change residue R (f.val (b - algebraMap R B r)) = 0 at hd
    rw [map_sub, f.val.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_sub] at hd
    exact (sub_eq_zero.mp hd).trans hr⟩
  invFun f := ⟨f.val, congrArg (fun g : B →+* ResidueField R => RingHom.ker g) f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

/-- Points of an integral valuation-ring algebra over the fraction field are integral. -/
noncomputable def valuationIntegralPointEquiv {C : Type*} [CommRing C] [Algebra O C]
    [Algebra.IsIntegral O C] : (C →ₐ[O] K) ≃ (C →ₐ[O] O) := by
  let lift (f : C →ₐ[O] K) : C →ₐ[O] O :=
    { toRingHom := f.toRingHom.codRestrict v.valuationSubring.toSubring fun x => by
        obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
          ((Algebra.IsIntegral.isIntegral (R := O) x).map f)
        change f x ∈ v.valuationSubring.toSubring
        rw [← ha]
        exact a.property
      commutes' := fun a => Subtype.ext (f.commutes a) }
  refine ⟨lift, fun f => (Algebra.ofId O K).comp f, ?_, ?_⟩
  · intro f
    ext x
    rfl
  · intro f
    ext x
    rfl

/-- The generic points of a finite local algebra over a valuation ring
can be read as integral points having the specified residue. -/
noncomputable def genericLocalPointsEquiv {C : Type*} [CommRing C] [Algebra O C]
    (p : Ideal C) [p.IsPrime] [Module.Finite O (Localization.AtPrime p)] :
    (K ⊗[O] Localization.AtPrime p →ₐ[K] K) ≃ ResiduePoints O p :=
  (AlgHom.liftEquiv O K (Localization.AtPrime p) K).symm.trans <|
    (valuationIntegralPointEquiv v).trans (localizationPointsEquiv O p)

end Counting
