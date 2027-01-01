module

public import SchubertCounting.Paper.CountingFPImpSpec

/-!
# The tests of the search for an improving product as rank queries

The two tests of the search (`Counting.FPNormRank.impRun`) compare subspaces of the form
`P(ker A)`: the points along a list of directions are the last coordinates of the kernel of the
chain equations, and the retained span is their sum. Their dimensions are differences of ranks
of block matrices, so each test is a bounded number of rank queries, which the rank algorithm for
systems affine in the signed letters answers:

* `Counting.FPNormRank.rightRank_fromRows`: `rank [A; P] = rank A + dim P(ker A)`;
* `Counting.FPNormRank.not_le_iff_finrank_lt`: `T ⊄ U` iff `dim U < dim (U + T)`;
* `Counting.FPNormRank.map_ker_sup`: `P₁(ker A₁) + P₂(ker A₂) = [P₁ P₂](ker diag(A₁, A₂))`.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

variable {E : Type*} [DivisionRing E]

section Rows

variable {ρ κ τ : Type*} [Fintype κ]

/-- The kernel of `[A; P]` is `ker A ∩ ker P`. -/
theorem rightKer_fromRows (A : Matrix ρ κ E) (P : Matrix τ κ E) :
    rightKer (Matrix.fromRows A P) = rightKer A ⊓ rightKer P := by
  ext x
  simp only [Submodule.mem_inf, mem_rightKer, Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    funext i
    cases i <;> simp [h1, h2]

/-- **`rank [A; P] = rank A + dim P(ker A)`.** -/
theorem rightRank_fromRows (A : Matrix ρ κ E) (P : Matrix τ κ E) :
    rightRank (Matrix.fromRows A P) =
      rightRank A + finrank Eᵐᵒᵖ ((rightKer A).map (mulVecRight P)) := by
  have h1 := rightRank_add_rightNullity (Matrix.fromRows A P)
  have h2 := rightRank_add_rightNullity A
  have h3 := finrank_eq_map_add P (rightKer A)
  have e1 : rightNullity (Matrix.fromRows A P) =
      finrank Eᵐᵒᵖ (rightKer A ⊓ rightKer P : Submodule Eᵐᵒᵖ (κ → E)) := by
    rw [rightNullity, rightKer_fromRows]
  have e2 : rightNullity A = finrank Eᵐᵒᵖ (rightKer A) := rfl
  omega

end Rows

/-- **`T ⊄ U` iff the sum `U + T` has larger dimension than `U`.** -/
theorem not_le_iff_finrank_lt {V : Type*} [AddCommGroup V] [Module Eᵐᵒᵖ V]
    [FiniteDimensional Eᵐᵒᵖ V] (T U : Submodule Eᵐᵒᵖ V) :
    ¬ T ≤ U ↔ finrank Eᵐᵒᵖ U < finrank Eᵐᵒᵖ (U ⊔ T : Submodule Eᵐᵒᵖ V) := by
  constructor
  · intro h
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le_sup_left fun h' => h (le_sup_right.trans h'))
  · intro h hle
    rw [sup_eq_left.2 hle] at h
    exact lt_irrefl _ h

section Sum

variable {ρ₁ κ₁ ρ₂ κ₂ τ : Type*} [Fintype κ₁] [Fintype κ₂]

/-- **The sum of two images of kernels is the image of the kernel of the block-diagonal
matrix.** -/
theorem map_ker_sup (A₁ : Matrix ρ₁ κ₁ E) (P₁ : Matrix τ κ₁ E) (A₂ : Matrix ρ₂ κ₂ E)
    (P₂ : Matrix τ κ₂ E) :
    (rightKer A₁).map (mulVecRight P₁) ⊔ (rightKer A₂).map (mulVecRight P₂) =
      (rightKer (Matrix.fromBlocks A₁ 0 0 A₂)).map (mulVecRight (Matrix.fromCols P₁ P₂)) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Sum.elim x 0, ?_, ?_⟩
      · refine mem_rightKer.2 ?_
        rw [Matrix.fromBlocks_mulVec]
        simp [(mem_rightKer.1 hx)]
      · simp [mulVecRight_apply]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Sum.elim 0 x, ?_, ?_⟩
      · refine mem_rightKer.2 ?_
        rw [Matrix.fromBlocks_mulVec]
        simp [(mem_rightKer.1 hx)]
      · simp [mulVecRight_apply]
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := mem_rightKer.1 hx
    rw [Matrix.fromBlocks_mulVec] at hx'
    have h1 : A₁ *ᵥ (x ∘ Sum.inl) = 0 := by
      funext i
      simpa using congrFun hx' (Sum.inl i)
    have h2 : A₂ *ᵥ (x ∘ Sum.inr) = 0 := by
      funext i
      simpa using congrFun hx' (Sum.inr i)
    have e : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    rw [mulVecRight_apply, e, Matrix.fromCols_mulVec_sumElim]
    exact Submodule.add_mem_sup ⟨_, mem_rightKer.2 h1, rfl⟩ ⟨_, mem_rightKer.2 h2, rfl⟩

end Sum

end FPNormRank

end Counting
