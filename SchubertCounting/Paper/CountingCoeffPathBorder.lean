module

public import SchubertCounting.Paper.CountingFPImpRank

/-!
# Rank of a bordered square

If a square pivot block is invertible, the rank of the bordered matrix is at most the size
of the pivot block exactly when its Schur complement vanishes. This applies over division
rings, including flattened tensor evaluations of affine systems.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E m n : Type*} [DivisionRing E] [Fintype m] [DecidableEq m] [Fintype n]

/-- A bordered square with an invertible pivot block has minimal rank exactly when its
lower-right block agrees with the product through the pivot block. -/
theorem rightRank_border_le_iff {A Ai : Matrix m m E} (hA : A * Ai = 1)
    (B : Matrix m n E) (C : Matrix n m E) (D : Matrix n n E) :
    rightRank (fromBlocks A B C D) ≤ Fintype.card m ↔ D = C * Ai * B := by
  classical
  constructor
  · intro h
    have hTop : rightRank (fromCols A B) = Fintype.card m := by
      have hr : LinearMap.range (mulVecRight (fromCols A B)) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro y
        refine ⟨Sum.elim (Ai *ᵥ y) 0, ?_⟩
        rw [mulVecRight_apply, fromCols_mulVec_sumElim, Matrix.mulVec_mulVec, hA,
          Matrix.one_mulVec, Matrix.mulVec_zero, add_zero]
      rw [rightRank, hr, finrank_top, finrank_columns]
    rw [← fromRows_fromCols_eq_fromBlocks, FPNormRank.rightRank_fromRows, hTop] at h
    have hz : (rightKer (fromCols A B)).map (mulVecRight (fromCols C D)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    refine matrix_eq_of_mulVec fun x => ?_
    let z : m ⊕ n → E := Sum.elim (-(Ai *ᵥ (B *ᵥ x))) x
    have hker : z ∈ rightKer (fromCols A B) := by
      rw [mem_rightKer]
      unfold z
      rw [fromCols_mulVec_sumElim, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hA,
        Matrix.one_mulVec, neg_add_cancel]
    have hmem : fromCols C D *ᵥ z ∈ (rightKer (fromCols A B)).map
        (mulVecRight (fromCols C D)) := ⟨z, hker, rfl⟩
    rw [hz, Submodule.mem_bot] at hmem
    unfold z at hmem
    rw [fromCols_mulVec_sumElim, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at hmem
    exact (neg_add_eq_zero.mp hmem).symm
  · rintro rfl
    have hfac : fromBlocks A B C (C * Ai * B) =
        fromRows A C * fromCols (1 : Matrix m m E) (Ai * B) := by
      rw [fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc A,
        hA, Matrix.one_mul, Matrix.mul_assoc C]
    rw [hfac]
    exact (rightRank_mul_le _ _).trans (rightRank_le_card _)

end Counting
