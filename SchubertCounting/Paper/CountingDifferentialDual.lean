module

public import SchubertCounting.Paper.CountingFormsBasic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Isomorphisms
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma

/-!
# Covectors as matrices

A covector on block matrices is represented by an ambient matrix `η` acting by `tr (η δg)`
(`exists_btr_eq_of_linear`). Over a field, a functional defined through a linear map `A` (on its
image) extends to all block matrices (`exists_btr_eq_comp`): this is the extension used in the proof
of the differential identity `D R_g D* = 𝒦` to choose a covector with prescribed values on a
subspace (extend the covector by zero on a complementary subspace and then linearly to all
matrices).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n h : ℕ}

/-- Every linear functional on block matrices is `M ↦ tr (κ M)` for a matrix `κ`. -/
theorem exists_btr_eq_of_linear {R : Type*} [CommRing R]
    (g : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →ₗ[R] R) :
    ∃ κ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), ∀ M, btr (κ * M) = g M := by
  refine ⟨Matrix.of fun i k => Matrix.of fun x y => g (single k i (single y x 1)), fun M => ?_⟩
  have hM : M = ∑ k, ∑ i, ∑ y, ∑ x, (M k i y x) • single k i (single y x (1 : R)) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [matrix_eq_sum_single (M k i)]
    have e : ∀ B : Matrix (Fin h) (Fin h) R, single k i B = singleAddMonoidHom k i B :=
      fun _ => rfl
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e, smul_single, smul_single, smul_eq_mul, _root_.mul_one]
  conv_rhs => rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, btr_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **Extension of a covector** (over a field). If `φ` vanishes on the kernel of a linear map
`A` into block matrices, there is a matrix `κ` with `tr (κ A(m)) = φ(m)` for all `m`. -/
theorem exists_btr_eq_comp {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (A : M →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) (φ : M →ₗ[K] K)
    (hker : ∀ m, A m = 0 → φ m = 0) :
    ∃ κ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K), ∀ m, btr (κ * A m) = φ m := by
  have hle : LinearMap.ker A ≤ LinearMap.ker φ := fun m hm => hker m hm
  let f : LinearMap.range A →ₗ[K] K :=
    ((LinearMap.ker A).liftQ φ hle).comp A.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ m, f ⟨A m, LinearMap.mem_range_self A m⟩ = φ m := fun m => by
    have : A.quotKerEquivRange.symm ⟨A m, LinearMap.mem_range_self A m⟩ =
        Submodule.Quotient.mk m := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, this,
      Submodule.liftQ_apply]
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  obtain ⟨κ, hκ⟩ := exists_btr_eq_of_linear g
  refine ⟨κ, fun m => ?_⟩
  rw [hκ, ← hf m, ← hg]
  rfl

end Counting
