module

public import SchubertCounting.Paper.CountingFullDifferentialTriangularTensor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-! # Reindexing and integral changes of the differential tensor -/

@[expose] public section

namespace Counting.FullDifferential

open Matrix
open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Simultaneously reindexing the coefficient matrix and both tensor factors leaves
the tensor unchanged. -/
theorem logTensorMatrix_reindex (e : ι ≃ κ) (p : ι → V) (C : Matrix ι ι ℤ) :
    logTensorMatrix (R := R) (p ∘ e.symm) (C.reindex e e) = logTensorMatrix p C := by
  unfold logTensorMatrix
  refine Fintype.sum_equiv e.symm _ _ fun i => ?_
  exact Fintype.sum_equiv e.symm _ _ fun j => rfl

omit [Fintype κ] in
private noncomputable def logBiTensorMatrix (p q : ι → V) (A : Matrix ι ι ℤ) : V ⊗[R] V :=
  ∑ i, ∑ j, (A j i : R) • (p i ⊗ₜ[R] q j)

omit [Fintype κ] in
private theorem logBiTensorMatrix_change (p : ι → V) (C M N : Matrix ι ι ℤ) :
    logBiTensorMatrix (R := R) (fun i => ∑ a, M i a • p a) (fun i => ∑ a, N i a • p a) C =
      logTensorMatrix p (Nᵀ * C * M) := by
  let T (i j a b : ι) := ((C j i : R) * ((M i a : R) * (N j b : R))) •
    (p a ⊗ₜ[R] p b)
  have hLeft (i j : ι) :
      (C j i : R) • ((∑ a, M i a • p a) ⊗ₜ[R] (∑ b, N j b • p b)) =
        ∑ a, ∑ b, T i j a b := by
    simp only [← Int.cast_smul_eq_zsmul R, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      Finset.smul_sum, TensorProduct.smul_tmul_smul, smul_smul, T]
    exact Finset.sum_comm
  have hRight (a b : ι) :
      (((Nᵀ * C * M) b a : ℤ) : R) • (p a ⊗ₜ[R] p b) = ∑ i, ∑ j, T i j a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  unfold logBiTensorMatrix logTensorMatrix
  simp only [hLeft, hRight]
  calc
    (∑ i, ∑ j, ∑ a, ∑ b, T i j a b) = ∑ i, ∑ a, ∑ j, ∑ b, T i j a b :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, T i j a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, T i j a b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, T i j a b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm

omit [Fintype κ] in
/-- Integral linear changes of the displayed vectors act on the tensor coefficient
matrix by congruence. No independence assumption is needed. -/
theorem logTensorMatrix_change (p : ι → V) (C M : Matrix ι ι ℤ) :
    logTensorMatrix (R := R) (fun i => ∑ a, M i a • p a) C =
      logTensorMatrix p (Mᵀ * C * M) :=
  logBiTensorMatrix_change p C M M

omit [Fintype κ] in
/-- Changing the two sides of a coordinate pairing by two integral matrices yields
the product of the second transpose with the first matrix. -/
theorem sum_tmul_of_coordinate_changes [DecidableEq ι] (p q r : ι → V)
    (M N : Matrix ι ι ℤ) (hq : ∀ i, q i = ∑ a, M i a • p a)
    (hr : ∀ i, r i = ∑ a, N i a • p a) :
    (∑ i, q i ⊗ₜ[R] r i) = logTensorMatrix p (Nᵀ * M) := by
  have h₁ : logBiTensorMatrix (R := R) q r 1 = ∑ i, q i ⊗ₜ[R] r i := by
    unfold logBiTensorMatrix
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [← h₁, funext hq, funext hr, logBiTensorMatrix_change, Matrix.mul_one]

variable [DecidableEq ι] [DecidableEq κ]

/-- Replacing the diagonal by a permuted diagonal plus integer combinations of
the first vectors preserves a determinant-one presentation of the tensor. -/
theorem exists_logTensorMatrix_opposite (o : ι → V) (δ d : κ → V)
    (C : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (hC : C.det = 1) (ρ : Equiv.Perm κ)
    (hShift : ∀ i, δ i - d (ρ i) ∈ AddSubgroup.closure (Set.range o)) :
    ∃ A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ, A.det = 1 ∧
      logTensorMatrix (R := R) (Sum.elim o δ) C = logTensorMatrix (Sum.elim o d) A := by
  classical
  have hspan (i : κ) : δ i - d (ρ i) ∈ Submodule.span ℤ (Set.range o) := by
    change _ ∈ (Submodule.span ℤ (Set.range o)).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure]
    exact hShift i
  choose S hS using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan i)
  let P : Matrix κ κ ℤ := (1 : Matrix κ κ ℤ).submatrix ρ id
  let M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ := fromBlocks 1 0 (Matrix.of S) P
  have hM : IsUnit M.det := by
    change IsUnit ((fromBlocks (1 : Matrix ι ι ℤ) 0 (Matrix.of S) P).det)
    rw [Matrix.det_fromBlocks_zero₁₂, det_one, one_mul]
    change IsUnit (((1 : Matrix κ κ ℤ).submatrix ρ id).det)
    rw [Matrix.det_permute, det_one, mul_one]
    exact (ρ.sign : ℤˣ).isUnit
  have hMU := Int.isUnit_iff.mp hM
  have hMd : M.det * M.det = 1 := by
    rcases hMU with hp | hn
    · rw [hp, mul_one]
    · rw [hn]
      decide
  have hRows : Sum.elim o δ = fun i => ∑ j, M i j • Sum.elim o d j := by
    funext i
    cases i with
    | inl i =>
        rw [Fintype.sum_sum_type]
        change o i = (∑ a, (1 : Matrix ι ι ℤ) i a • o a) + ∑ b, (0 : ℤ) • d b
        simp [Matrix.one_apply, ite_smul]
    | inr i =>
        have hP : ∑ j, P i j • d j = d (ρ i) := by
          simp [P, Matrix.one_apply, ite_smul]
        rw [Fintype.sum_sum_type]
        change δ i = (∑ a, S i a • o a) + ∑ b, P i b • d b
        rw [hS, hP, sub_add_cancel]
  refine ⟨Mᵀ * C * M, ?_, ?_⟩
  · simp only [Matrix.det_mul, Matrix.det_transpose, hC, mul_one, hMd]
  · rw [hRows]
    exact logTensorMatrix_change (R := R) (Sum.elim o d) C M

end Counting.FullDifferential
