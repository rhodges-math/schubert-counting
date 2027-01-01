module

public import SchubertCounting.Paper.CountingRankRoundMain

/-!
# Extending an invertible square of blocks

The Schur complement of a chosen invertible square has a nonzero entry whenever the original
matrix has higher rank. Selecting its row and column extends the square.
-/

@[expose] public section

namespace Counting.FPNormRank

open SkewFields Matrix

section Pivot

variable {D : Type*} [DivisionRing D] {n k : ℕ}

private theorem isUnit_border (A : Matrix (Fin k) (Fin k) D) [Invertible A]
    (B : Matrix (Fin k) (Fin 1) D) (C : Matrix (Fin 1) (Fin k) D)
    (E : Matrix (Fin 1) (Fin 1) D) (h : (E - C * ⅟A * B) 0 0 ≠ 0) :
    IsUnit (fromBlocks A B C E) := by
  refine (isUnit_iff_mulVec_eq_zero _).mpr fun v hv => ?_
  let u : Fin k → D := fun i => v (.inl i)
  let w : Fin 1 → D := fun i => v (.inr i)
  rw [fromBlocks_mulVec] at hv
  have htop : A *ᵥ u + B *ᵥ w = 0 := congrArg (fun x i => x (.inl i)) hv
  have hbot : C *ᵥ u + E *ᵥ w = 0 := congrArg (fun x i => x (.inr i)) hv
  have hu : u = -(⅟A *ᵥ (B *ᵥ w)) := by
    rw [← one_mulVec u, ← invOf_mul_self A, ← mulVec_mulVec,
      eq_neg_of_add_eq_zero_left htop, mulVec_neg]
  have hs : (E - C * ⅟A * B) *ᵥ w = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hu, mulVec_neg, add_comm, ← sub_eq_add_neg] at hbot
    exact hbot
  have hw₀ := congrFun hs (0 : Fin 1)
  rw [mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply] at hw₀
  have hw : w = 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1), Pi.zero_apply]
    exact (mul_eq_zero.mp hw₀).resolve_left h
  rw [hw, mulVec_zero, mulVec_zero, neg_zero] at hu
  funext i
  rcases i with (i | i)
  · exact congrFun hu i
  · exact congrFun hw i

/-- An invertible square smaller than the rank can be extended by one row and one column. -/
theorem exists_extend_unit_submatrix (M : Matrix (Fin n) (Fin n) D)
    (R S : Fin k → Fin n) (hRS : IsUnit (M.submatrix R S)) (hk : k < rightRank M) :
    ∃ i j, IsUnit (M.submatrix (Fin.snoc R i) (Fin.snoc S j)) := by
  classical
  let A := M.submatrix R S
  obtain ⟨inst⟩ := (nonempty_invertible_iff_isUnit A).mpr hRS
  let _ : Invertible A := inst
  let X := M.submatrix id S * ⅟A
  let Y := M.submatrix R id
  have hne : M ≠ X * Y := by
    intro he
    have hr := (rightRank_mul_le X Y).trans (rightRank_le_card X)
    rw [← he, Fintype.card_fin] at hr
    omega
  have hs : ∃ i j, M i j ≠ (X * Y) i j := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hs
  let B : Matrix (Fin k) (Fin 1) D := fun a _ => M (R a) j
  let C : Matrix (Fin 1) (Fin k) D := fun _ b => M i (S b)
  let E : Matrix (Fin 1) (Fin 1) D := fun _ _ => M i j
  have hU : IsUnit (fromBlocks A B C E) := by
    apply isUnit_border
    rw [Matrix.sub_apply, sub_ne_zero]
    simp only [X, Y, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at hij
    simp only [Matrix.mul_apply]
    exact hij
  have h := hU.map (reindexRingEquiv D (finSumFinEquiv (m := k) (n := 1))).toRingHom
  change IsUnit (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C E)) at h
  refine ⟨i, j, ?_⟩
  convert h using 1
  ext a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
    simp [reindex_apply, fromBlocks, A, B, C, E]

end Pivot

end Counting.FPNormRank
