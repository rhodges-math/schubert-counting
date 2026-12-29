import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import SchubertCounting.Paper.CountingSpanTensorRank

/-! # Lattice indices from a common tensor -/

namespace Counting

open Module Matrix
open scoped TensorProduct

variable {ι V : Type*} [Fintype ι]
  [AddCommGroup V] [Module ℚ V]

/-- Contracting both sides reads the congruence transform of the coefficient matrix. -/
theorem rowTensorMatrix_coord (b : Basis ι ℚ V) (u : ι → V) (A : Matrix ι ι ℚ)
    (i j : ι) :
    b.coord i (contractRowTensor (b.coord j) (rowTensorMatrix u A)) =
      (b.toMatrix u * A * (b.toMatrix u)ᵀ) i j := by
  simp only [rowTensorMatrix, map_sum, LinearMap.map_smul, contractRowTensor_tmul, smul_eq_mul,
    Basis.coord_apply, Basis.toMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The sum of two basis lattices has an integral basis which extends to a rational basis. -/
private theorem exists_sum_lattice_basis (p q : Basis ι ℚ V) :
    ∃ b : Basis ι ℚ V, AddSubgroup.closure (Set.range b) =
      AddSubgroup.closure (Set.range p) ⊔ AddSubgroup.closure (Set.range q) := by
  let M := Submodule.span ℤ (Set.range p ∪ Set.range q)
  have hspan : Submodule.span ℚ (M : Set V) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← p.span_eq]
    exact Submodule.span_mono fun _ h => Submodule.subset_span (Or.inl h)
  let _ : Submodule.IsLattice ℚ M :=
    ⟨Submodule.fg_span ((Set.finite_range p).union (Set.finite_range q)), hspan⟩
  let B := Module.Free.chooseBasis ℤ M
  let D := B.reindex ((B.extendOfIsLattice ℚ).indexEquiv p)
  let b := D.extendOfIsLattice ℚ
  refine ⟨b, ?_⟩
  have h : Set.range b = M.subtype '' Set.range D := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [b]
  calc
    AddSubgroup.closure (Set.range b) = M.toAddSubgroup := by
      rw [← Submodule.span_int_eq_addSubgroupClosure, h, ← Submodule.map_span, D.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    _ = _ := by
      simp [M, Submodule.span_union, Submodule.sup_toAddSubgroup,
        Submodule.span_int_eq_addSubgroupClosure]

/-- If a common tensor has coefficient determinant of absolute value one in both bases,
the two integral spans have the same index in their sum. -/
theorem relIndex_eq_of_unimodular_tensor [DecidableEq ι] (p q : Basis ι ℚ V) {A B : Matrix ι ι ℚ}
    (hA : |A.det| = 1) (hB : |B.det| = 1)
    (hT : rowTensorMatrix p A = rowTensorMatrix q B) :
    (AddSubgroup.closure (Set.range p)).relIndex
        (AddSubgroup.closure (Set.range p) ⊔ AddSubgroup.closure (Set.range q)) =
      (AddSubgroup.closure (Set.range q)).relIndex
        (AddSubgroup.closure (Set.range p) ⊔ AddSubgroup.closure (Set.range q)) := by
  obtain ⟨b, hb⟩ := exists_sum_lattice_basis p q
  have hp : AddSubgroup.closure (Set.range p) ≤ AddSubgroup.closure (Set.range b) := by
    rw [hb]
    exact le_sup_left
  have hq : AddSubgroup.closure (Set.range q) ≤ AddSubgroup.closure (Set.range b) := by
    rw [hb]
    exact le_sup_right
  rw [← hb]
  have hM : b.toMatrix p * A * (b.toMatrix p)ᵀ = b.toMatrix q * B * (b.toMatrix q)ᵀ := by
    ext i j
    rw [← rowTensorMatrix_coord b p A, ← rowTensorMatrix_coord b q B, hT]
  have hd := congrArg (fun C : Matrix ι ι ℚ => |C.det|) hM
  simp only [Matrix.det_mul, Matrix.det_transpose, abs_mul, hA, hB, mul_one] at hd
  have hd' : |(b.toMatrix p).det| = |(b.toMatrix q).det| :=
    (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [pow_two] using hd)
  have hc :
      ((AddSubgroup.closure (Set.range p)).relIndex (AddSubgroup.closure (Set.range b)) : ℚ) =
        ((AddSubgroup.closure (Set.range q)).relIndex (AddSubgroup.closure (Set.range b)) : ℚ) := by
    rw [AddSubgroup.relIndex_eq_abs_det _ _ hp p b rfl rfl,
      AddSubgroup.relIndex_eq_abs_det _ _ hq q b rfl rfl, Basis.det_apply, Basis.det_apply]
    exact hd'
  exact_mod_cast hc

end Counting
