module

public import SchubertCounting.Paper.CountingCotangentTransition
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! # Naturality of the canonical cotangent one-form -/

@[expose] public section

open KaehlerDifferential
open scoped TensorProduct

namespace Counting

noncomputable section

variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B]

/-- Evaluation against a tangent vector commutes with étale scalar extension. -/
theorem cotangentDualMap_apply_map (u : Module.Dual A Ω[A⁄k]) (m : Ω[A⁄k]) :
    cotangentDualMap k A B u (KaehlerDifferential.map k k A B m) =
      algebraMap A B (u m) := by
  have h : (tensorKaehlerEquivOfFormallyEtale k A B).symm (KaehlerDifferential.map k k A B m) =
      1 ⊗ₜ[A] m := by
    rw [LinearEquiv.symm_apply_eq, tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul,
      one_smul]
  simp only [cotangentDualMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.dualMap_apply,
    h, TauCeti.Module.Dual.baseChangeEvaluation_tmul, mul_one, one_mul]

variable {L : Type*} [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L]

/-- Pull a cotangent point back along the ring transition. -/
def affineCotangentPullbackPoint (p : AffineCotangentRing k B →ₐ[B] L) :
    AffineCotangentRing k A →ₐ[A] L where
  toRingHom := p.toRingHom.comp (affineCotangentMap k A B)
  commutes' a := by
    change p (affineCotangentMap k A B (algebraMap A (AffineCotangentRing k A) a)) = _
    rw [affineCotangentMap_algebraMap, AlgHom.commutes, IsScalarTower.algebraMap_apply A B L]

/-- The canonical one-form in two affine charts agrees under their étale
transition, including the projected tangent vector. -/
theorem affineCotangentForm_etale_natural {ι : Type*} [Fintype ι] (b : Module.Basis ι A Ω[A⁄k])
    (p : AffineCotangentRing k B →ₐ[B] L) (d : Ω[B⁄k] →ₗ[B] L) :
    affineCotangentForm b (affineCotangentPullbackPoint k A B p)
      ((d.restrictScalars A).comp (KaehlerDifferential.map k k A B)) =
      affineCotangentForm ((isBaseChange_of_formallyEtale k A B).basis b) p d := by
  classical
  let h := isBaseChange_of_formallyEtale k A B
  let c := h.basis b
  have hc (j : ι) : c j = KaehlerDifferential.map k k A B (b j) := h.basis_apply b j
  have hu (i : ι) : c.dualBasis i = cotangentDualMap k A B (b.dualBasis i) := by
    apply c.ext
    intro j
    rw [hc, cotangentDualMap_apply_map, ← hc]
    rw [c.dualBasis_apply_self, b.dualBasis_apply_self]
    by_cases hj : j = i <;> simp [hj]
  change
    (∑ i, affineCotangentPoint (affineCotangentPullbackPoint k A B p) (b.dualBasis i) *
      d (KaehlerDifferential.map k k A B (b i))) =
      ∑ i, affineCotangentPoint p (c.dualBasis i) * d (c i)
  apply Finset.sum_congr rfl
  intro i _
  rw [hu, hc]
  change p (affineCotangentMap k A B (SymmetricAlgebra.ι A _ (b.dualBasis i))) * _ = _
  rw [affineCotangentMap_ι]
  rfl

end

end Counting
