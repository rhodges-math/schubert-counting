module

public import SchubertCounting.Paper.CountingFPNormRankSys
public import SchubertCounting.Paper.CountingFPRoundTrials

/-! # Rank under a matrix representation of a division ring -/

@[expose] public section

namespace Counting

open Matrix SkewFields

private theorem exists_rank_unit_submatrix {D : Type*} [DivisionRing D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) : ∀ u ≤ rightRank A,
    ∃ R S : Fin u → Fin n, IsUnit (A.submatrix R S) := by
  intro u
  induction u with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Fin.elim0, (isUnit_iff_mulVec_eq_zero _).mpr ?_⟩
    intro v _
    funext i
    exact Fin.elim0 i
  | succ u ih =>
    intro hu
    obtain ⟨R, S, h⟩ := ih ((Nat.le_succ u).trans hu)
    obtain ⟨i, j, hij⟩ := FPNormRank.exists_extend_unit_submatrix A R S h hu
    exact ⟨Fin.snoc R i, Fin.snoc S j, hij⟩

private theorem rightRank_flatMat_fin_map_eq {A D ι : Type*} [DivisionRing A] [DivisionRing D]
    [Fintype ι] [DecidableEq ι] {n : ℕ}
    (φ : A →+* Matrix ι ι D) (M : Matrix (Fin n) (Fin n) A) :
    rightRank (flatMat (M.map φ)) = rightRank M * Fintype.card ι := by
  apply le_antisymm (FPNormRank.rightRank_flatMat_map_le φ M)
  obtain ⟨R, S, h⟩ := exists_rank_unit_submatrix M (rightRank M) le_rfl
  have hRank := card_le_rightRank_of_ker _
    ((isUnit_iff_mulVec_eq_zero _).mp (isUnit_flatMat_map φ h))
  rw [Fintype.card_prod, Fintype.card_fin] at hRank
  have hSub := rightRank_submatrix_le (flatMat (M.map φ)) (Prod.map R id) (Prod.map S id)
  change rightRank (flatMat ((M.submatrix R S).map φ)) ≤ _ at hSub
  exact hRank.trans hSub

/-- Flattening the image of a division-ring matrix multiplies its rank by the block size. -/
theorem rightRank_flatMat_map_eq {A D ι n : Type*} [DivisionRing A] [DivisionRing D]
    [Fintype ι] [DecidableEq ι] [Fintype n]
    (φ : A →+* Matrix ι ι D) (M : Matrix n n A) :
    rightRank (flatMat (M.map φ)) = rightRank M * Fintype.card ι := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let e' : Fin (Fintype.card n) × ι ≃ n × ι := e.prodCongr (.refl _)
  have h := rightRank_flatMat_fin_map_eq φ (M.submatrix e e)
  change rightRank ((flatMat (M.map φ)).submatrix e' e') =
    rightRank (M.submatrix e e) * Fintype.card ι at h
  simpa only [FPNormRank.rightRank_submatrix_equiv] using h

end Counting
