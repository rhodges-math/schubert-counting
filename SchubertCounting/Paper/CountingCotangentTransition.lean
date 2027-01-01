module

public import SchubertCounting.Paper.CountingCotangentBaseChange
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-! # Base change of the affine cotangent ring -/

@[expose] public section

open KaehlerDifferential
open scoped TensorProduct

namespace Counting

noncomputable section

variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B]

/-- The transition of affine cotangent rings above a formally étale map. -/
def affineCotangentMap : AffineCotangentRing k A →+* AffineCotangentRing k B := by
  letI : Algebra A (AffineCotangentRing k B) :=
    ((algebraMap B (AffineCotangentRing k B)).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B (AffineCotangentRing k B) := IsScalarTower.of_algebraMap_eq' rfl
  let j : Module.Dual B Ω[B⁄k] →ₗ[B] AffineCotangentRing k B := SymmetricAlgebra.ι B _
  let g : Module.Dual A Ω[A⁄k] →ₗ[A] AffineCotangentRing k B :=
    { toFun := fun u => j (cotangentDualMap k A B u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun a u => by
        change j (cotangentDualMap k A B (a • u)) = a • j (cotangentDualMap k A B u)
        rw [map_smul, ← IsScalarTower.algebraMap_smul B a (cotangentDualMap k A B u),
          map_smul, IsScalarTower.algebraMap_smul B] }
  exact (SymmetricAlgebra.lift g).toRingHom

/-- The cotangent transition on tangent vectors is their scalar extension. -/
@[simp]
theorem affineCotangentMap_ι (u : Module.Dual A Ω[A⁄k]) :
    affineCotangentMap k A B (SymmetricAlgebra.ι A _ u) =
      SymmetricAlgebra.ι B _ (cotangentDualMap k A B u) := by
  exact SymmetricAlgebra.lift_ι_apply _ u

/-- The cotangent transition restricts to the ring map on the base ring. -/
@[simp]
theorem affineCotangentMap_algebraMap (a : A) :
    affineCotangentMap k A B (algebraMap A (AffineCotangentRing k A) a) =
      algebraMap B (AffineCotangentRing k B) (algebraMap A B a) := by
  exact AlgHom.commutes _ a

private theorem affineCotangentRingHom_ext {R : Type*} [CommRing R]
    {f g : AffineCotangentRing k A →+* R}
    (hScalar : ∀ a, f (algebraMap A (AffineCotangentRing k A) a) =
      g (algebraMap A (AffineCotangentRing k A) a))
    (hModule : ∀ u, f (SymmetricAlgebra.ι A _ u) = g (SymmetricAlgebra.ι A _ u)) :
    f = g := by
  apply RingHom.ext
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap a => exact hScalar a
  | ι u => exact hModule u
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The cotangent transition along the identity is the identity. -/
@[simp]
theorem affineCotangentMap_self :
    affineCotangentMap k A A = RingHom.id (AffineCotangentRing k A) := by
  apply affineCotangentRingHom_ext
  · intro a
    rw [affineCotangentMap_algebraMap]
    rfl
  · intro u
    rw [affineCotangentMap_ι, cotangentDualMap_self]
    rfl

variable (C : Type*) [CommRing C] [Algebra k C] [Algebra A C] [Algebra B C]
    [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    [Algebra.FormallyEtale A C] [Algebra.FormallyEtale B C] in
/-- Cotangent transitions compose. -/
theorem affineCotangentMap_trans :
    (affineCotangentMap k B C).comp (affineCotangentMap k A B) = affineCotangentMap k A C := by
  apply affineCotangentRingHom_ext
  · intro a
    simp only [RingHom.comp_apply, affineCotangentMap_algebraMap,
      IsScalarTower.algebraMap_apply A B C]
  · intro u
    simp only [RingHom.comp_apply, affineCotangentMap_ι, cotangentDualMap_trans]

/-- A linear equivalence of modules induces an algebra equivalence of their symmetric algebras. -/
def symmetricAlgebraCongr {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R N :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι R N ∘ₗ e.toLinearMap))
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M ∘ₗ e.symm.toLinearMap))
    (by
      apply SymmetricAlgebra.algHom_ext
      ext x
      simp)
    (by
      apply SymmetricAlgebra.algHom_ext
      ext x
      simp)

private theorem symmetricAlgebraCongr_ι {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (u : M) :
    symmetricAlgebraCongr e (SymmetricAlgebra.ι R M u) = SymmetricAlgebra.ι R N (e u) := by
  exact SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι R N ∘ₗ e.toLinearMap) u

/-- The affine cotangent ring of the target is the scalar extension of the
cotangent ring of the source. -/
def affineCotangentBaseChangeEquiv [Algebra.Smooth k A] :
    B ⊗[A] AffineCotangentRing k A ≃ₐ[B] AffineCotangentRing k B :=
  SymmetricAlgebra.scalarTensorBialgEquiv.toAlgEquiv.trans
    (symmetricAlgebraCongr (cotangentDualExtension k A B))

/-- The base change isomorphism on the elements of the target ring. -/
theorem affineCotangentBaseChangeEquiv_tmul_one [Algebra.Smooth k A] (b : B) :
    affineCotangentBaseChangeEquiv k A B (b ⊗ₜ[A] 1) =
      algebraMap B (AffineCotangentRing k B) b := by
  change affineCotangentBaseChangeEquiv k A B (algebraMap B (B ⊗[A] AffineCotangentRing k A) b) = _
  exact (affineCotangentBaseChangeEquiv k A B).commutes b

/-- The base change isomorphism restricts to the cotangent transition. -/
theorem cotangentBaseChangeEquiv_includeRight [Algebra.Smooth k A] :
    (affineCotangentBaseChangeEquiv k A B).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := A) (A := B)
        (B := AffineCotangentRing k A)).toRingHom =
    affineCotangentMap k A B := by
  apply affineCotangentRingHom_ext
  · intro a
    change affineCotangentBaseChangeEquiv k A B
      (1 ⊗ₜ[A] algebraMap A (AffineCotangentRing k A) a) = _
    have h : (1 : B) ⊗ₜ[A] algebraMap A (AffineCotangentRing k A) a =
        algebraMap A B a ⊗ₜ[A] (1 : AffineCotangentRing k A) := by
      simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [h, affineCotangentBaseChangeEquiv_tmul_one, affineCotangentMap_algebraMap]
  · intro u
    change symmetricAlgebraCongr (cotangentDualExtension k A B)
      (SymmetricAlgebra.scalarTensorBialgEquiv
        (1 ⊗ₜ[A] SymmetricAlgebra.ι A _ u)) = _
    rw [SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι, symmetricAlgebraCongr_ι,
      cotangentDualExtension_one_tmul, affineCotangentMap_ι]

end

end Counting
