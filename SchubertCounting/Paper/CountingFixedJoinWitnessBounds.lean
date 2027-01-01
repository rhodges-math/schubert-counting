module

public import SchubertCounting.Paper.CountingFixedJoinWitnessLeft
public import SchubertCounting.Paper.CountingFixedJoinWitnessRight

/-! # Minor sizes and the state bound for first-list witness realizations -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields MulOpposite

variable {D : Type} [DivisionRing D] {m n : ℕ}

private theorem rightRank_le_rows {a b : Type*} [Fintype a] [Fintype b] (A : Matrix a b (Laur D)) :
    rightRank A ≤ Fintype.card a := by
  unfold rightRank
  exact (Submodule.finrank_le _).trans_eq (finrank_columns)

/-- A minimum-order right minor has no more coordinates than the number of original
coefficient states. -/
theorem exists_min_right_minor (Q : Matrix (Fin m) (Fin n) (Laur D)) :
    ∃ (r : ℕ) (I : Fin r → Fin m) (L : Fin r → Fin n) (A : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      r ≤ m ∧ rightRank Q = r ∧ A.val = Q.submatrix I L ∧
        ∀ (I' : Fin r → Fin m) (L' : Fin r → Fin n),
          detOrder A.val ≤ detOrder (Q.submatrix I' L') := by
  obtain ⟨I, L, A, hA, hMin⟩ := exists_min_rank_minor Q
  exact ⟨rightRank Q, I, L, A, (rightRank_le_rows Q).trans_eq (Fintype.card_fin _), rfl, hA, hMin⟩

/-- The minimum-order left minor uses the right rank of the opposite transpose.
Its chosen square is returned in the original coefficient ring. -/
theorem exists_min_left_minor (F : Matrix (Fin n) (Fin m) (Laur D)) :
    ∃ (r : ℕ) (I : Fin r → Fin n) (L : Fin r → Fin m) (A : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      r ≤ m ∧ rightRank (reverseLaur F) = r ∧ A.val = F.submatrix I L ∧
        ∀ (L' : Fin r → Fin m) (I' : Fin r → Fin n),
          detOrder A.val ≤ detOrder ((reverseLaur F).submatrix L' I') := by
  obtain ⟨r, L, I, B, hr, hRank, hB, hMin⟩ := exists_min_right_minor (reverseLaur F)
  have hUnit : IsUnit (F.submatrix I L) := by
    apply (reverseLaur_isUnit _).mp
    change IsUnit ((reverseLaur F).submatrix L I)
    exact hB ▸ B.isUnit
  obtain ⟨A, hA⟩ := hUnit
  refine ⟨r, I, L, A, hr, hRank, hA, fun L' I' => ?_⟩
  have he : reverseLaur A.val = B.val := by
    rw [hA, hB]
    rfl
  simpa only [← he, detOrder_reverseLaur] using hMin L' I'

/-- The bordered witness has the base pencil, the target pencil, and the selected
coordinates. At an active join their total state count is at most the paper's bound. -/
theorem affineWitness_card_le {α : Type*} [Fintype α] {s h r : ℕ}
    (hh : 0 < h) (hα : Fintype.card α ≤ h + h) (hr : r ≤ s) :
    Fintype.card (((Fin s × Fin h) ⊕ (Fin s × α)) ⊕ Fin r) ≤ 4 * h * s := by
  have hsa := Nat.mul_le_mul_left s hα
  rw [Nat.mul_add] at hsa
  have hs := Nat.le_mul_of_pos_right s hh
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
  rw [Nat.mul_comm h s]
  omega

end Counting.FixedJoin
