module

public import SchubertCounting.Paper.CountingFPImpRank

/-! # The rank of a represented affine matrix from its bordered pencil -/

@[expose] public section

namespace Counting.FPNormRank

open Matrix Module MulOpposite SkewFields

variable {E : Type*} [DivisionRing E] {m p q : ℕ}

/-- The bordered pencil has the state rank plus the rank of the represented matrix. -/
theorem sampleBorder_rank {Q Qi : Matrix (Fin m) (Fin m) E}
    (h₁ : Q * Qi = 1) (h₂ : Qi * Q = 1)
    (B : Matrix (Fin m) (Fin q) E) (C : Matrix (Fin p) (Fin m) E) :
    rightRank (fromBlocks Q (-B) C (0 : Matrix (Fin p) (Fin q) E)) =
      m + rightRank (C * Qi * B) := by
  let A := fromCols Q (-B)
  let D := fromCols C (0 : Matrix (Fin p) (Fin q) E)
  have hTop : rightRank A = m := by
    have hRange : LinearMap.range (mulVecRight A) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨Sum.elim (Qi *ᵥ y) 0, ?_⟩
      rw [mulVecRight_apply, show A = fromCols Q (-B) from rfl, fromCols_mulVec_sumElim,
        mulVec_mulVec, h₁, one_mulVec, mulVec_zero, add_zero]
    rw [rightRank, hRange, finrank_top, finrank_columns, Fintype.card_fin]
  have hImage : (rightKer A).map (mulVecRight D) =
      LinearMap.range (mulVecRight (C * Qi * B)) := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x ∈ rightKer A at hx
      rw [mem_rightKer, show A = fromCols Q (-B) from rfl, fromCols_mulVec,
        neg_mulVec, ← sub_eq_add_neg] at hx
      have hy := congrArg (Qi *ᵥ ·) (sub_eq_zero.mp hx)
      rw [mulVec_mulVec, h₂, one_mulVec] at hy
      refine ⟨x ∘ Sum.inr, ?_⟩
      simp only [mulVecRight_apply, D, fromCols_mulVec, zero_mulVec, add_zero, hy,
        mulVec_mulVec, ← Matrix.mul_assoc]
    · rintro ⟨x, rfl⟩
      let y := Sum.elim (Qi *ᵥ (B *ᵥ x)) x
      have hKer : y ∈ rightKer A := by
        rw [mem_rightKer, show A = fromCols Q (-B) from rfl]
        change fromCols Q (-B) *ᵥ Sum.elim (Qi *ᵥ (B *ᵥ x)) x = 0
        rw [fromCols_mulVec_sumElim, mulVec_mulVec, h₁, one_mulVec, neg_mulVec, add_neg_cancel]
      refine ⟨y, hKer, ?_⟩
      simp only [mulVecRight_apply, D, y, fromCols_mulVec_sumElim, zero_mulVec, add_zero,
        mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← fromRows_fromCols_eq_fromBlocks, rightRank_fromRows, hTop, hImage]
  rfl

end Counting.FPNormRank
