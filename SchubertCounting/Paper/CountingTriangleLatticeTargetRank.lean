module

public import SchubertCounting.Paper.CountingTriangleLatticeTargetBridge
public import SchubertCounting.Paper.CountingTensorFactorSpans

/-! # Full rank and opposition of a Monge target -/

@[expose] public section

namespace Counting

open Matrix Module
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An invertible coefficient matrix on an independent family gives a tensor of
rank equal to the size of that family. -/
theorem tensorRank_rowTensorMatrix_of_det (a : ι → V) (ha : LinearIndependent ℚ a)
    (C : Matrix ι ι ℚ) (hC : C.det ≠ 0) :
    tensorRank (rowTensorMatrix a C) = Fintype.card ι := by
  let S := Submodule.span ℚ (Set.range a)
  let T := rowTensorMatrix a C
  let R := LinearMap.range (tensorContraction T)
  have haS (i : ι) : a i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hT : T ∈ rowTensorSpan S := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨a i, haS i, a j, haS j, rfl⟩
  have hRS : R ≤ S := by
    rintro _ ⟨f, rfl⟩
    exact contractRowTensor_mem hT f
  have hCols (j : ι) : (∑ i, C i j • a i) ∈ R := by
    obtain ⟨f, hf⟩ := exists_rowTensorCoord ha j
    exact ⟨f, contractRowTensor_matrix a C hf⟩
  have hUnit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have hId : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hUnit
  have hSR : S ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have he :
        (∑ l, C⁻¹ l j • (∑ i, C i l • a i)) = a j := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, mul_comm (C⁻¹ _ _), ← Matrix.mul_apply, hId]
      simp [Matrix.one_apply, ite_smul]
    rw [← he]
    exact Submodule.sum_mem R (fun l _ => R.smul_mem _ (hCols l))
  change Module.finrank ℚ R = _
  rw [le_antisymm hRS hSR]
  exact Module.finrank_eq_card_basis (Basis.span ha)

section Target

variable {m : ℕ} {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- A strictly Monge target and the standard flag are opposite. The normalized
target tensor on the integral lattice has full rank. -/
theorem exists_mongeTarget_lift_tensor_rank (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) D}
    (hg : ∀ i j, i < j → g i j = 0) (hn : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    ∃ A : MongeTargetLift ν ψ g,
      InUpperOrbit Fin.revPerm g ∧ tensorRank (A.tensor + rowDiagTensor ν ψ g g) =
        numLower (m + 1) := by
  obtain ⟨A, C, _, hC, hT⟩ := exists_mongeTarget_integral ν ψ hg hn hm hi
  have hgEq : g = A.left.val * permBlock Fin.revPerm * A.diagonal.val * A.right.val :=
    A.target_eq.symm.trans (congrArg Units.val A.matrix_eq)
  have hOpp : InUpperOrbit Fin.revPerm g :=
    ⟨A.left.val, A.diagonal.val * A.right.val, A.leftUni.inUpperBorel,
      A.diagUnit.inUpperBorel.mul A.rightUni.inUpperBorel, hgEq.trans (Matrix.mul_assoc _ _ _)⟩
  let Cq : Matrix (Fin A.basisValues.length) (Fin A.basisValues.length) ℚ :=
    C.map (Int.castRingHom ℚ)
  have hCq : Cq.det = 1 := by
    change ((Int.castRingHom ℚ).mapMatrix C).det = 1
    rw [← (Int.castRingHom ℚ).map_det, hC, map_one]
  have hLen : Fintype.card (Fin A.basisValues.length) = numLower (m + 1) := by
    rw [← Module.finrank_eq_card_basis (Basis.span A.valuesIndependent), ← A.values_span]
    exact Module.finrank_eq_card_basis (Basis.span hi)
  refine ⟨A, hOpp, ?_⟩
  rw [hT]
  exact (tensorRank_rowTensorMatrix_of_det A.basisValues.get A.valuesIndependent Cq
    (hCq.trans_ne one_ne_zero)).trans hLen

end Target

variable {m : ℕ} {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The intrinsic exchange tensor with the original diagonal pairing has the
manuscript's target rank, and the Monge target flags are opposite. -/
theorem monge_target_exchange_tensor_rank (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ)
    (hg : ∀ i j, i < j → A.val i j = 0) (hn : ∀ i j, j ≤ i → A.val i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (A.val e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (A.val e.row e.col)))) :
    InUpperOrbit Fin.revPerm A.val ∧
      tensorRank (matrixExchangeTensor ν ψ A + rowDiagTensor ν ψ A.val A.val) =
        numLower (m + 1) := by
  obtain ⟨B, hOpp, hRank⟩ := exists_mongeTarget_lift_tensor_rank ν ψ hg hn hm hi
  have hEq : B.target = A := Units.ext B.target_eq
  rw [B.tensor_eq_exchangeTensor ν ψ, hEq] at hRank
  exact ⟨hOpp, hRank⟩

end Counting
