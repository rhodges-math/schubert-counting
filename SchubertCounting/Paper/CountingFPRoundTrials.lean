module

public import SchubertCounting.Paper.CountingFPRoundPivot

/-!
# Testing a square of whole blocks by affine trials

The cyclic division algebra gives invertible whole-block extensions. The central
specialization bound detects each extension by tests over the cyclic field.
-/

@[expose] public section

namespace Counting.FPNormRank

open SkewFields Matrix

section FlatRank

variable {A E ι : Type*} [DivisionRing A] [DivisionRing E] [Fintype ι] [DecidableEq ι]

/-- Flattening can multiply a block rank by at most the block size. -/
theorem rightRank_flatMat_map_le (f : A →+* Matrix ι ι E) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    rightRank (flatMat (M.map f)) ≤ rightRank M * Fintype.card ι := by
  obtain ⟨P, Q, -, -, hM, -, -⟩ := exists_rank_factor M
  conv_lhs => rw [hM, Matrix.map_mul, flatMatBlk_mul]
  exact (rightRank_mul_le _ _).trans ((rightRank_le_card _).trans (by simp))

/-- Restriction to chosen rows and columns of whole blocks. -/
def wholeSub {n k : ℕ} (P : Matrix (Fin n × ι) (Fin n × ι) E)
    (R S : Fin k → Fin n) : Matrix (Fin k × ι) (Fin k × ι) E :=
  P.submatrix (Prod.map R id) (Prod.map S id)

end FlatRank

section Trials

variable {A E L ι : Type*} [DivisionRing A] [DivisionRing E] [Field L] [Algebra L E]
  [Fintype ι] [DecidableEq ι] {n k : ℕ} (f : A →+* Matrix ι ι (Laur E))
  (M : Matrix (Fin n) (Fin n) A) (P₀ P₁ : Matrix (Fin n × ι) (Fin n × ι) E)
  (hM : flatMat (M.map f) = affZ P₀ P₁) (R S : Fin k → Fin n)

include hM

private theorem flatMat_wholeSub :
    flatMat ((M.submatrix R S).map f) = affZ (wholeSub P₀ R S) (wholeSub P₁ R S) := by
  calc
    _ = wholeSub (flatMat (M.map f)) R S := rfl
    _ = _ := by rw [hM]; rfl

/-- A full-rank specialization witnesses invertibility over the division ring of blocks. -/
theorem isUnit_of_round_trial (hι : 0 < Fintype.card ι) {α : L}
    (hα : k * Fintype.card ι ≤ rightRank (wholeSub (P₀ + α • P₁) R S)) :
    IsUnit (M.submatrix R S) := by
  change k * Fintype.card ι ≤ rightRank (wholeSub P₀ R S + α • wholeSub P₁ R S) at hα
  have h := le_rank_affZ _ _ α hα
  rw [← flatMat_wholeSub f M P₀ P₁ hM R S] at h
  have hle : k * Fintype.card ι ≤ rightRank (M.submatrix R S) * Fintype.card ι :=
    h.trans (rightRank_flatMat_map_le f _)
  apply (isUnit_iff_mulVec_eq_zero _).mpr
  apply ker_of_card_le_rightRank
  rw [Fintype.card_fin]
  exact Nat.le_of_mul_le_mul_right hle hι

/-- An invertible square of blocks has full rank at one of the trial scalars. -/
theorem exists_round_trial (hRS : IsUnit (M.submatrix R S)) (T : Finset L)
    (hT : k * Fintype.card ι < T.card) :
    ∃ α ∈ T, k * Fintype.card ι ≤ rightRank (wholeSub (P₀ + α • P₁) R S) := by
  have h := isUnit_flatMat_map f hRS
  have hr := card_le_rightRank_of_ker _ ((isUnit_iff_mulVec_eq_zero _).mp h)
  rw [flatMat_wholeSub f M P₀ P₁ hM R S, Fintype.card_prod, Fintype.card_fin] at hr
  exact exists_good_scalar _ _ hr T hT

/-- Until the requested size is reached, some row, column and trial scalar extend the
selected square. -/
theorem exists_round_pivot_trial {t : ℕ} (hk : k < t) (ht : t ≤ n)
    (hRank : (t - 1) * Fintype.card ι < rightRank (P₀ + P₁))
    (hRS : IsUnit (M.submatrix R S)) (T : Finset L) (hT : n * Fintype.card ι < T.card) :
    ∃ i j, ∃ α ∈ T, (k + 1) * Fintype.card ι ≤
      rightRank (wholeSub (P₀ + α • P₁) (Fin.snoc R i) (Fin.snoc S j)) := by
  have hExt : rightRank (P₀ + P₁) ≤ rightRank (flatMat (M.map f)) := by
    rw [hM]
    apply le_rank_affZ P₀ P₁ (1 : L)
    simp only [one_smul]
    exact le_rfl
  have hRankM : k < rightRank M := by
    apply Nat.lt_of_mul_lt_mul_right
    calc
      k * Fintype.card ι ≤ (t - 1) * Fintype.card ι := Nat.mul_le_mul_right _ (by omega)
      _ < rightRank (P₀ + P₁) := hRank
      _ ≤ rightRank (flatMat (M.map f)) := hExt
      _ ≤ rightRank M * Fintype.card ι := rightRank_flatMat_map_le f M
  obtain ⟨i, j, hij⟩ := exists_extend_unit_submatrix M R S hRS hRankM
  obtain ⟨α, hα, hr⟩ := exists_round_trial f M P₀ P₁ hM _ _ hij T
    ((Nat.mul_le_mul_right _ (show k + 1 ≤ n by omega)).trans_lt hT)
  exact ⟨i, j, α, hα, hr⟩

end Trials

end Counting.FPNormRank
