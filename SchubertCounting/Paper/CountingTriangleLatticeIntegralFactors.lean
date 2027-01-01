module

public import SchubertCounting.Paper.CountingTriangleLatticeTargetRank
public import SchubertCounting.Paper.CountingValueLatticeLabel
public import SchubertCounting.Paper.CountingFullDifferentialCoefficientChange

/-! # Integral factor bases of an intrinsic target tensor -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V]

omit [DecidableEq ι] [Module ℚ V] in
private theorem exists_integral_rows (a q : ι → V)
    (hq : ∀ i, q i ∈ AddSubgroup.closure (Set.range a)) :
    ∃ M : Matrix ι ι ℤ, ∀ i, q i = ∑ j, M i j • a j := by
  have hm (i) : q i ∈ Submodule.span ℤ (Set.range a) := by
    change q i ∈ (Submodule.span ℤ (Set.range a)).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure]
    exact hq i
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hm i)
  exact ⟨fun i j => c i j, fun i => (hc i).symm⟩

private theorem closure_eq_of_integral_row_det (a q : ι → V)
    (ha : LinearIndependent ℚ a) (hq : LinearIndependent ℚ q)
    (hQ : ∀ i, q i ∈ AddSubgroup.closure (Set.range a))
    (M : Matrix ι ι ℤ) (hM : IsUnit M.det) (hRows : ∀ i, q i = ∑ j, M i j • a j) :
    AddSubgroup.closure (Set.range q) = AddSubgroup.closure (Set.range a) := by
  have h := relIndex_of_integral_matrix ha hq Mᵀ (fun i => hRows i)
  rw [Matrix.det_transpose, Int.isUnit_iff_natAbs_eq.mp hM] at h
  exact le_antisymm ((AddSubgroup.closure_le _).mpr (Set.range_subset_iff.mpr hQ))
    (AddSubgroup.relIndex_eq_one.mp h)

/-- In a full-length decomposition of an integral unimodular tensor, if both
displayed factor families lie in the lattice, each generates the whole lattice. -/
theorem integral_factor_bases_of_unimodular (a x y : ι → V)
    (ha : LinearIndependent ℚ a)
    (hx : ∀ i, x i ∈ AddSubgroup.closure (Set.range a))
    (hy : ∀ i, y i ∈ AddSubgroup.closure (Set.range a))
    (C : Matrix ι ι ℤ) (hC : IsUnit C.det)
    (hT : rowTensorMatrix a (fun i j => (C i j : ℚ)) = ∑ i, x i ⊗ₜ[ℚ] y i) :
    LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
      AddSubgroup.closure (Set.range x) = AddSubgroup.closure (Set.range a) ∧
      AddSubgroup.closure (Set.range y) = AddSubgroup.closure (Set.range a) := by
  let B : Matrix ι ι ℚ := C.map (Int.castRingHom ℚ)
  have hB : B.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix C).det ≠ 0
    rw [← (Int.castRingHom ℚ).map_det]
    exact Int.cast_ne_zero.mpr hC.ne_zero
  obtain ⟨hIx, hIy, -, -⟩ :=
    tensor_fullRank_factor_spans (rowTensorMatrix a B) x y hT
      (tensorRank_rowTensorMatrix_of_det a ha B hB)
  obtain ⟨M, hM⟩ := exists_integral_rows a x hx
  obtain ⟨N, hN⟩ := exists_integral_rows a y hy
  have hPair : (∑ i, x i ⊗ₜ[ℚ] y i) =
      rowTensorMatrix a (fun i j => (((Mᵀ * N) i j : ℤ) : ℚ)) := by
    rw [FullDifferential.sum_tmul_of_coordinate_changes (R := ℚ) a x y M N hM hN]
    change rowTensorMatrix a (fun i j => (((Nᵀ * M)ᵀ i j : ℤ) : ℚ)) = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMat : C = Mᵀ * N := by
    ext i j
    obtain ⟨f, hf⟩ := exists_rowTensorCoord ha j
    have h := congrArg (contractRowTensor f) (hT.trans hPair)
    rw [contractRowTensor_matrix a _ hf, contractRowTensor_matrix a _ hf] at h
    have he := ha.fintypeLinearCombination_injective (show
      Fintype.linearCombination ℚ a (fun i => (C i j : ℚ)) =
        Fintype.linearCombination ℚ a (fun i => (((Mᵀ * N) i j : ℤ) : ℚ)) from h)
    exact_mod_cast congrFun he i
  rw [hMat, Matrix.det_mul, Matrix.det_transpose] at hC
  obtain ⟨hMD, hND⟩ := IsUnit.mul_iff.mp hC
  exact ⟨hIx, hIy, closure_eq_of_integral_row_det a x ha hIx hx M hMD hM,
    closure_eq_of_integral_row_det a y ha hIy hy N hND hN⟩

end Counting
