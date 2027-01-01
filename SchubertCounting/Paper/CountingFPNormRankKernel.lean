module

public import SchubertCounting.Paper.CountingFPNormRank

/-!
# A projector onto the right kernel from a pivot minor

The independent rows determine the kernel. Correct each standard input by a vector
supported in the pivot columns, with the correction computed by one pivot inverse.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

variable {E : Type*} [DivisionRing E] {p q r : ℕ}

/-- Insert coordinates in the selected column positions. -/
def pivotInject (S : Fin r → Fin q) : Matrix (Fin q) (Fin r) E :=
  (1 : Matrix (Fin q) (Fin q) E).submatrix id S

/-- Multiplication by the insertion matrix takes the selected columns. -/
theorem mul_pivotInject (S : Fin r → Fin q) (M : Matrix (Fin p) (Fin q) E) :
    M * pivotInject S = M.submatrix id S :=
  Matrix.mul_submatrix_one (Equiv.refl _) S M

/-- Selecting rows commutes with multiplication of the remaining matrices. -/
theorem submatrix_mul_rows {m n t : ℕ} (A : Matrix (Fin m) (Fin n) E)
    (B : Matrix (Fin n) (Fin q) E) (R : Fin t → Fin m) :
    (A.submatrix R id) * B = (A * B).submatrix R id := by
  ext i j
  rfl

/-- The selected rows of any maximal invertible minor determine the right kernel. -/
theorem rightKer_pivotRows (M : Matrix (Fin p) (Fin q) E) (R : Fin r → Fin p)
    (S : Fin r → Fin q) (hRank : rightRank M = r) (hP : IsUnit (M.submatrix R S)) :
    rightKer (M.submatrix R id) = rightKer M := by
  have hl := rightRank_submatrix_le (M.submatrix R id) id S
  change rightRank (M.submatrix R S) ≤ rightRank (M.submatrix R id) at hl
  rw [(rightRank_eq_iff_isUnit _).2 hP] at hl
  have hr : rightRank (M.submatrix R id) = r :=
    le_antisymm ((rightRank_submatrix_le M R id).trans hRank.le) hl
  have hFull := rightRank_add_rightNullity M
  have hRows := rightRank_add_rightNullity (M.submatrix R id)
  rw [hRank, Fintype.card_fin] at hFull
  rw [hr, Fintype.card_fin] at hRows
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by unfold rightNullity at hFull hRows; omega)
  intro x hx
  rw [mem_rightKer] at hx ⊢
  exact funext fun i => congrFun hx (R i)

/-- The projector determined by the inverse of the pivot minor. -/
def kernelProj (M : Matrix (Fin p) (Fin q) E) (R : Fin r → Fin p)
    (S : Fin r → Fin q) (Pi : Matrix (Fin r) (Fin r) E) : Matrix (Fin q) (Fin q) E :=
  1 - pivotInject S * Pi * M.submatrix R id

/-- The columns of the projector span the right kernel of the original matrix. -/
theorem range_kernelProj (M : Matrix (Fin p) (Fin q) E) (R : Fin r → Fin p) (S : Fin r → Fin q)
    (Pi : Matrix (Fin r) (Fin r) E) (hRank : rightRank M = r)
    (h₁ : M.submatrix R S * Pi = 1) (h₂ : Pi * M.submatrix R S = 1) :
    LinearMap.range (mulVecRight (kernelProj M R S Pi)) = rightKer M := by
  have hUnit : IsUnit (M.submatrix R S) := ⟨⟨_, Pi, h₁, h₂⟩, rfl⟩
  rw [← rightKer_pivotRows M R S hRank hUnit]
  have hProj : M.submatrix R id * kernelProj M R S Pi = 0 := by
    rw [kernelProj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_pivotInject]
    change M.submatrix R id - M.submatrix R S * Pi * M.submatrix R id = _
    rw [h₁, Matrix.one_mul, sub_self]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [mem_rightKer, mulVecRight_apply, mulVec_mulVec, hProj, zero_mulVec]
  · intro x hx
    rw [mem_rightKer] at hx
    refine ⟨x, ?_⟩
    rw [mulVecRight_apply, kernelProj, sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero,
      sub_zero]

end FPNormRank

end Counting

