module

public import SchubertCounting.Paper.CountingFoldedOutput

/-! # Rank certificates for rectangular folded pencils -/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {a b d h l t : ℕ}

/-- A subspace of coefficient rows vanishing at the nodes contributes its dimension
to the evaluation defect. -/
theorem foldedEval_defect_ge (x : Fin b → k) (p : Fin t → Fin d → E)
    (ht : t = finrank E (Submodule.span E (Set.range p))) (V : Submodule E (Fin d → E))
    (hV : V ≤ Submodule.span E (Set.range p))
    (hz : ∀ v ∈ V, foldedRowEval (E := E) x v = 0) :
    finrank E V ≤ t -
      rightRank (Matrix.of fun (i : Fin t) (j : Fin b) => foldedEval (x j) (p i)) := by
  let W := Submodule.span E (Set.range p)
  let F := (foldedRowEval (E := E) x).domRestrict W
  let P := LinearMap.ker F
  let f : V →ₗ[E] P := (Submodule.inclusion hV).codRestrict P (fun v =>
    LinearMap.mem_ker.mpr (hz v v.2))
  have hf : Function.Injective f := by
    intro u v h
    apply Submodule.inclusion_injective hV
    exact congrArg Subtype.val h
  have hP : finrank E V ≤ finrank E P := LinearMap.finrank_le_finrank_of_injective hf
  have he := LinearMap.finrank_range_add_finrank_ker F
  have hr : LinearMap.range F = W.map (foldedRowEval (E := E) x) :=
    LinearMap.range_domRestrict _ _
  rw [hr, ← foldedEval_rank x p] at he
  change _ + finrank E P = finrank E W at he
  have hWt : finrank E W = t := ht.symm
  rw [hWt] at he
  omega

/-- The tensor sum with central rectangular factors. -/
def foldedTensor (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) k) : Matrix (Fin a × Fin h) (Fin a × Fin b) E :=
  Matrix.of fun (i, j) (p, q) => ∑ f, A f i p * algebraMap k E (Y f j q)

/-- The matrix of a central rectangular evaluation on each input row. -/
def foldedOutputMat (Y : Matrix (Fin h) (Fin b) k) (V : Matrix (Fin a) (Fin b) E) :
    Matrix (Fin a) (Fin h) E :=
  V * (Y.map (algebraMap k E))ᵀ

/-- A row of the output is the central rectangular matrix applied to the matching input row. -/
theorem foldedOutputMat_apply (Y : Matrix (Fin h) (Fin b) k) (V : Matrix (Fin a) (Fin b) E)
    (i : Fin a) (j : Fin h) :
    foldedOutputMat Y V i j = ((Y.map (algebraMap k E)) *ᵥ V.row i) j := by
  simp only [foldedOutputMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.mulVec, dotProduct, Matrix.row_apply]
  exact Finset.sum_congr rfl fun u _ => (Algebra.commutes (Y j u) (V i u)).symm

/-- Every column of the output is in the right span of the input columns. -/
theorem foldedOutputMat_col_mem (Y : Matrix (Fin h) (Fin b) k) (V : Matrix (Fin a) (Fin b) E)
    (j : Fin h) : (foldedOutputMat Y V).col j ∈ LinearMap.range (mulVecRight V) :=
  ⟨fun q => algebraMap k E (Y j q), rfl⟩

/-- Evaluating the rectangular tensor pencil is the sum of the images of the output columns. -/
theorem foldedTensor_apply (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) k) (V : Matrix (Fin a) (Fin b) E)
    (i : Fin a) (j : Fin h) :
    (foldedTensor A Y *ᵥ fun p => V p.1 p.2) (i, j) =
      (∑ f, A f *ᵥ (foldedOutputMat (Y f) V).col j) i := by
  simp only [foldedTensor, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Matrix.col_apply, foldedOutputMat_apply, Matrix.map_apply, Matrix.row_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ p : Fin a, ∑ f : Fin l, ∑ q : Fin b,
        A f i p * (algebraMap k E (Y f j q) * V p q) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Counting
