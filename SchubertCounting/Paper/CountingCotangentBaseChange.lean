module

public import SchubertCounting.Paper.CountingAffineCotangent
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import Init.Data.Repr
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import TauCeti.LinearAlgebra.TensorProduct.Basis

/-! # Affine cotangent transition maps along étale morphisms -/

@[expose] public section

open KaehlerDifferential
open scoped TensorProduct

namespace Counting

noncomputable section

variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B]

/-- Scalar extension of tangent vectors along an étale map. -/
def cotangentDualMap : Module.Dual A Ω[A⁄k] →ₗ[A] Module.Dual B Ω[B⁄k] :=
  (((tensorKaehlerEquivOfFormallyEtale k A B).symm.dualMap.toLinearMap.comp
    TauCeti.Module.Dual.baseChangeEvaluation).restrictScalars A).comp
    (TensorProduct.mk A B _ 1)

/-- The scalar extension of a tangent vector on a differential. -/
theorem cotangentDualMap_apply_D (u : Module.Dual A Ω[A⁄k]) (a : A) :
    cotangentDualMap k A B u (D k B (algebraMap A B a)) =
      algebraMap A B (u (D k A a)) := by
  simp only [cotangentDualMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.dualMap_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TauCeti.Module.Dual.baseChangeEvaluation_tmul, mul_one, one_mul]

/-- The étale differential identification makes this scalar extension an
isomorphism when the base ring is smooth. -/
def cotangentDualExtension [Algebra.Smooth k A] :
    B ⊗[A] Module.Dual A Ω[A⁄k] ≃ₗ[B] Module.Dual B Ω[B⁄k] :=
  TauCeti.Module.Dual.baseChangeEvaluationEquiv.trans
    (tensorKaehlerEquivOfFormallyEtale k A B).symm.dualMap

/-- The extension sends `1 ⊗ u` to the scalar extension of `u`. -/
@[simp]
theorem cotangentDualExtension_one_tmul [Algebra.Smooth k A] (u : Module.Dual A Ω[A⁄k]) :
    cotangentDualExtension k A B (1 ⊗ₜ[A] u) = cotangentDualMap k A B u := by
  change (tensorKaehlerEquivOfFormallyEtale k A B).symm.dualMap
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[A] u)) = _
  rw [TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply]
  rfl

private theorem cotangentDual_ext {u v : Module.Dual B Ω[B⁄k]}
    (h : ∀ a : A, u (D k B (algebraMap A B a)) = v (D k B (algebraMap A B a))) :
    u = v := by
  let g := KaehlerDifferential.map k k A B
  apply (KaehlerDifferential.isBaseChange_of_formallyEtale k A B).algHom_ext
  have hcomp : (u.restrictScalars A).comp g = (v.restrictScalars A).comp g := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change u (g (D k A a)) = v (g (D k A a))
    simpa only [g, KaehlerDifferential.map_D] using h a
  intro m
  exact LinearMap.congr_fun hcomp m

variable {k A}

/-- The scalar extension along the identity is the identity. -/
@[simp]
theorem cotangentDualMap_self (u : Module.Dual A Ω[A⁄k]) :
    cotangentDualMap k A A u = u := by
  apply cotangentDual_ext k A A
  intro a
  rw [cotangentDualMap_apply_D]
  rfl

variable (k A) (C : Type*) [CommRing C] [Algebra k C] [Algebra A C] [Algebra B C]
    [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    [Algebra.FormallyEtale A C] [Algebra.FormallyEtale B C]

/-- Scalar extensions of tangent vectors compose. -/
theorem cotangentDualMap_trans (u : Module.Dual A Ω[A⁄k]) :
    cotangentDualMap k B C (cotangentDualMap k A B u) = cotangentDualMap k A C u := by
  apply cotangentDual_ext k A C
  intro a
  calc
    _ = algebraMap B C (cotangentDualMap k A B u (D k B (algebraMap A B a))) := by
      rw [IsScalarTower.algebraMap_apply A B C, cotangentDualMap_apply_D]
    _ = algebraMap A C (u (D k A a)) := by
      rw [cotangentDualMap_apply_D, ← IsScalarTower.algebraMap_apply A B C]
    _ = _ := (cotangentDualMap_apply_D k A C u a).symm

end

end Counting
