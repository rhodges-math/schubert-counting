module

public import SchubertCounting.ReductiveGroups.Lie.Exponential.NilpotentExponentialConjugation
public import Mathlib.Algebra.Lie.AdjointAction.Derivation

/-!
# Injective Adjoint Exponential

Transfer a finite adjoint exponential through an injective Lie representation. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L A : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [Ring A] [Algebra K A]

omit [CharZero K] in
/-- An injective Lie representation reflects nilpotence of the adjoint of a
represented associative-nilpotent element. -/
theorem InjectiveAdjointExponential.ad_of_injective_representation
    (f : L →ₗ⁅K⁆ A) (hf : Function.Injective f) (x : L)
    (hx : IsNilpotent (f x)) : IsNilpotent (LieAlgebra.ad K L x) := by
  have htarget : IsNilpotent (associativeAdjoint (K := K) (f x)) :=
    associativeAdjoint_nilpotent hx
  have hinter : associativeAdjoint (K := K) (f x) ∘ₗ f.toLinearMap =
      f.toLinearMap ∘ₗ LieAlgebra.ad K L x := by
    rw [associativeAdjoint_eq_ad]
    ext y
    exact (f.map_lie x y).symm
  obtain ⟨m, hm⟩ := htarget
  refine ⟨m, ?_⟩
  ext y
  have hpow := LinearMap.congr_fun
    (Module.End.commute_pow_left_of_commute hinter m) y
  have hz : f (((LieAlgebra.ad K L x) ^ m) y) = 0 := by
    simpa [hm] using hpow.symm
  exact hf (by simpa using hz)

/-- The finite exponential of a nilpotent Lie adjoint as a Lie
automorphism, with scalar parameter `t`. -/
def nilpotentLieAdjointExponential (x : L)
    (hx : IsNilpotent (LieAlgebra.ad K L x)) (t : K) : L ≃ₗ⁅K⁆ L := by
  letI : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  letI : LieAlgebra ℚ L :=
    { lie_smul := by
        intro q a b
        exact LieAlgebra.lie_smul (R := K) (algebraMap ℚ K q) a b }
  have ht : IsNilpotent (LieAlgebra.ad K L (t • x)) := by
    simpa using hx.smul t
  have hd : IsNilpotent ((LieDerivation.ad K L (t • x)).toLinearMap) := by
    have heq : (LieDerivation.ad K L (t • x)).toLinearMap =
        LieAlgebra.ad K L (t • x) := by
      ext y
      simp
    rw [heq]
    exact ht
  exact LieDerivation.exp (LieDerivation.ad K L (t • x)) hd

/-- The adjoint exponential has a parameter-independent nilpotency cutoff. -/
theorem NilpotentLieAdjointExponential.apply_sum (x : L)
    (hx : IsNilpotent (ad K L x)) (t : K) (y : L) :
    nilpotentLieAdjointExponential x hx t y =
      ∑ j ∈ Finset.range (nilpotencyClass (ad K L x)),
        (j.factorial : K)⁻¹ • ((ad K L (t • x)) ^ j) y := by
  let : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  let : LieAlgebra ℚ L :=
    { lie_smul := by
        intro q a b
        exact LieAlgebra.lie_smul (R := K) (algebraMap ℚ K q) a b }
  let : Module ℚ (Module.End K L) :=
    Module.compHom (Module.End K L) (algebraMap ℚ K)
  let z : L := t • x
  have hpow : (ad K L z) ^ nilpotencyClass (ad K L x) = 0 := by
    have heq : ad K L z = t • ad K L x := by simp [z]
    rw [heq, smul_pow, pow_nilpotencyClass hx, smul_zero]
  change IsNilpotent.exp ((LieDerivation.ad K L z).toLinearMap) y = _
  have heq : (LieDerivation.ad K L z).toLinearMap = ad K L z := by
    ext v
    simp
  rw [heq, IsNilpotent.exp_eq_sum hpow]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (algebraMap ℚ K ((j.factorial : ℚ)⁻¹)) • ((ad K L z) ^ j) y = _
  simp [z]

/-- The coefficients of the nilpotent adjoint exponential. -/
theorem NilpotentLieAdjointExponential.apply_coefficients (x : L)
    (hx : IsNilpotent (ad K L x)) (t : K) (y : L) :
    nilpotentLieAdjointExponential x hx t y =
      ∑ j ∈ Finset.range (nilpotencyClass (ad K L x)),
        (t ^ j / (j.factorial : K)) • ((ad K L x) ^ j) y := by
  rw [NilpotentLieAdjointExponential.apply_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, smul_pow, div_eq_mul_inv]
  rw [LinearMap.smul_apply, smul_smul]
  congr 1
  exact mul_comm _ _

/-- The represented finite adjoint exponential is conjugation by the finite
associative exponential, with the same scalar sign on both sides. -/
theorem NilpotentLieAdjointExponential.representation
    (f : L →ₗ⁅K⁆ A) (hf : Function.Injective f) (x : L)
    (hx : IsNilpotent (f x)) (t : K) (y : L) :
    f (nilpotentLieAdjointExponential x
      (InjectiveAdjointExponential.ad_of_injective_representation f hf x hx) t y) =
      associativeExponential (K := K) (t • f x) * f y *
        associativeExponential (K := K) (-(t • f x)) := by
  let : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  let : Module ℚ A := Module.compHom A (algebraMap ℚ K)
  let : Module ℚ (Module.End K L) :=
    Module.compHom (Module.End K L) (algebraMap ℚ K)
  let : Module ℚ (Module.End K A) :=
    Module.compHom (Module.End K A) (algebraMap ℚ K)
  have hsource : IsNilpotent (LieAlgebra.ad K L (t • x)) := by
    simpa using (InjectiveAdjointExponential.ad_of_injective_representation f hf x hx).smul t
  have himage : IsNilpotent (f (t • x)) := by
    rw [map_smul]
    exact hx.smul t
  have htarget : IsNilpotent (associativeAdjoint (K := K) (f (t • x))) :=
    associativeAdjoint_nilpotent himage
  have hinter : associativeAdjoint (K := K) (f (t • x)) ∘ₗ f.toLinearMap =
      f.toLinearMap ∘ₗ LieAlgebra.ad K L (t • x) := by
    rw [associativeAdjoint_eq_ad]
    ext z
    exact (f.map_lie (t • x) z).symm
  have hcomm := Module.End.commute_exp_left_of_commute hsource htarget hinter
  have heq : f (nilpotentLieAdjointExponential x
      (InjectiveAdjointExponential.ad_of_injective_representation f hf x hx) t y) =
      associativeAdjointExponential (K := K) (f (t • x)) (f y) := by
    change f (IsNilpotent.exp ((LieDerivation.ad K L (t • x)).toLinearMap) y) =
      IsNilpotent.exp (associativeAdjoint (K := K) (f (t • x))) (f y)
    have hd : (LieDerivation.ad K L (t • x)).toLinearMap =
        LieAlgebra.ad K L (t • x) := by
      ext z
      simp
    rw [hd]
    exact (LinearMap.congr_fun hcomm y).symm
  rw [associativeAdjoint_exp_apply himage] at heq
  simpa only [map_smul, map_neg] using heq

end ReductiveGroups
