module

public import SchubertCounting.Paper.CountingFoldedRectangle
public import SchubertCounting.Paper.CountingFoldedConjugate
public import SchubertCounting.Paper.CountingFoldedTensorBlocks

/-! # Rank after padding and conjugating the fixed rectangular test -/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {K L E : Type*} [Field K] [Field L] [DivisionRing E]
variable {a b h l : ℕ}

/-- Extend the input side of a rectangular substitution with zero columns. -/
def foldedPadded {R : Type*} [Zero R] (Y : Matrix (Fin h) (Fin b) R) :
    Matrix (Fin h) (Fin h) R :=
  Matrix.of fun i j => if hj : j.val < b then Y i ⟨j.val, hj⟩ else 0

section Rank

variable [Algebra K E]

/-- The padded substitution has at least the rank of the rectangle it contains. -/
theorem foldedPadded_rank (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) K) (hb : b ≤ h) :
    rightRank (foldedTensor A Y) ≤ rightRank (tensMat A fun i => foldedPadded (Y i)) := by
  have he : (tensMat A fun i => foldedPadded (Y i)).submatrix id
      (Prod.map id (Fin.castLE hb)) = foldedTensor A Y := by
    refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
    simp [tensMat, foldedTensor, foldedPadded, j.isLt]
  rw [← he]
  exact rightRank_submatrix_le _ _ _

/-- If the rectangular test is injective, padding gives rank at least the number of input columns.
-/
theorem foldedPadded_rank_of_injective (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin b) K) (hb : b ≤ h)
    (hY : Function.Injective (mulVecRight (foldedTensor A Y))) :
    a * b ≤ rightRank (tensMat A fun i => foldedPadded (Y i)) := by
  have hr := rightRank_add_rightNullity (foldedTensor A Y)
  have hn : rightNullity (foldedTensor A Y) = 0 :=
    Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hY)
  rw [hn, add_zero, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hr
  exact hr.symm.le.trans (foldedPadded_rank A Y hb)

/-- Multiplying each copy-index factor by common invertible matrices preserves right rank. -/
theorem foldedCopy_rank (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin h) (Fin h) K) (P Q : Matrix (Fin h) (Fin h) K)
    (hP : IsUnit P) (hQ : IsUnit Q) :
    rightRank (tensMat A fun i => P * Y i * Q) = rightRank (tensMat A Y) := by
  let f := algebraMap K E
  have hp : IsUnit (foldedRepeatHom (a := a) (P.map f)) :=
    (hP.map f.mapMatrix).map foldedRepeatHom
  have hq : IsUnit (foldedRepeatHom (a := a) (Q.map f)) :=
    (hQ.map f.mapMatrix).map foldedRepeatHom
  have hPc (i j : Fin h) (x : E) : Commute ((P.map f) i j) x := Algebra.commutes _ _
  have he : tensMat A (fun i => P * Y i * Q) =
      foldedRepeatHom (P.map f) * tensMat A Y * foldedRepeatHom (Q.map f) := by
    rw [← foldedBlocks_eq_tensMat, ← foldedBlocks_eq_tensMat A Y,
      foldedBlocks_mul_left _ _ _ hPc, foldedBlocks_mul_right]
    simp only [Matrix.map_mul, f]
  rw [he, rightRank_mul_isUnit hq, rightRank_isUnit_mul hp]

end Rank

section Conjugate

variable [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

/-- Vandermonde conjugation preserves the padded rank across the central field extension. -/
theorem foldedConjugate_rank (σ : L ≃ₐ[K] L) (α : L)
    (hα : Function.Injective (fun p : Fin (h + 1) => (σ ^ p.val) α))
    (A : Fin l → Matrix (Fin a) (Fin a) E) (Y : Fin l → Matrix (Fin (h + 1)) (Fin (h + 1)) K) :
    rightRank (tensMat A fun i => foldedConjugate σ α (Y i)) = rightRank (tensMat A Y) := by
  let P := foldedVandermonde (m := h) σ α
  have hP := foldedVandermonde_isUnit σ α hα
  have hQ : IsUnit (Ring.inverse P) := isUnit_ringInverse.mpr hP
  have he : tensMat A (fun i => (Y i).map (algebraMap K L)) = tensMat A Y := by
    refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
    simp only [tensMat, Matrix.map_apply, IsScalarTower.algebraMap_apply K L E]
  rw [← he]
  exact foldedCopy_rank A (fun i => (Y i).map (algebraMap K L)) P (Ring.inverse P) hP hQ

end Conjugate

end Counting
