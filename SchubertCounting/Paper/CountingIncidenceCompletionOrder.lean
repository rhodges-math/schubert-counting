module

public import SchubertCounting.Paper.CountingIncidenceOrder
public import SchubertCounting.Paper.CountingIncidenceCompletionEval

/-!
# Determinant order of the completed pencil

The original columns give the incidence operator after elimination. The
fresh columns are zero in the update equations, so elimination leaves
their observation entries intact.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix SkewFields CostChange BruhatIntervals.TypeA

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

section Ring

variable {k R : Type*} [Ring k] [Ring R]

/-- Reindex the rows of the evaluated completion to match its columns. -/
noncomputable def completedRingSquare (φ : k →+* R) {d : ℕ}
    (v : CompletionLetter a a' z d → R)
    (e : Fin (Fintype.card (AllowedPos z)) ⊕ Fin d → LowerPos n) :
    Matrix (CompletionColumn a a' z d) (CompletionColumn a a' z d) R :=
  (evalOverRing φ (completedPencil a a' z d) v).submatrix
    (Sum.elim Sum.inl (Sum.inr ∘ e)) id

/-- The original incidence columns with the fresh observation columns appended. -/
noncomputable def joinedOperator {d : ℕ} (v : CompletionLetter a a' z d → R) :
    Matrix (LowerPos n) (Fin (Fintype.card (AllowedPos z)) ⊕ Fin d) R :=
  fun e => Sum.elim
    (fun j => operator a a' z (extendParams (completionX a a' z v))
      (extendParams (completionY a a' z v)) e (allowedNumber z j))
    (fun j => v (freshLetter a a' z e j))

/-- Express the solved update variables in the original source columns and
extend by zero on the fresh columns. -/
noncomputable def completionSolution {d : ℕ} (v : CompletionLetter a a' z d → R) :
    Matrix (Fin (schedule a a' z).length) (Fin (Fintype.card (AllowedPos z)) ⊕ Fin d) R :=
  fun t => Sum.elim (fun j => (supportUpdateSystem a a' z).sol
    (completionUpdates a a' z v) (.inl t) j) (fun _ => 0)

/-- The version block of the completed matrix is the original update block. -/
theorem completedRingSquare_updateBlock (φ : k →+* R) {d : ℕ}
    (v : CompletionLetter a a' z d → R)
    (e : Fin (Fintype.card (AllowedPos z)) ⊕ Fin d → LowerPos n) :
    (completedRingSquare a a' z φ v e).toBlocks₁₁ =
      ((supportUpdateSystem a a' z).square (completionUpdates a a' z v)).submatrix
        Sum.inl Sum.inl :=
  Matrix.ext (fun i j => eval_completed_update_original_ring a a' z φ v i (.inl j))

/-- Eliminating the update columns is a block-triangular factorization
over any ring, including a ring of tensor substitution matrices. -/
theorem completedSquare_factor {d : ℕ}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (φ : k →+* R) (v : CompletionLetter a a' z d → R)
    (e : Fin (Fintype.card (AllowedPos z)) ⊕ Fin d → LowerPos n) :
    let Q := completedRingSquare a a' z φ v e
    Q * fromBlocks 1 (completionSolution a a' z v) 0 1 =
      fromBlocks Q.toBlocks₁₁ 0 Q.toBlocks₂₁ ((joinedOperator a a' z v).submatrix e id) := by
  let U := supportUpdateSystem a a' z
  let q := completionUpdates a a' z v
  let Q := completedRingSquare a a' z φ v e
  let A := Q.toBlocks₁₁
  let C := Q.toBlocks₂₁
  let J := (joinedOperator a a' z v).submatrix e id
  let V := completionSolution a a' z v
  have hstep (i j : Fin (schedule a a' z).length) :
      Q (.inl i) (.inl j) = U.square q (.inl i) (.inl j) :=
    eval_completed_update_original_ring a a' z φ v i (.inl j)
  have hinput (i : Fin (schedule a a' z).length) (j : Fin (Fintype.card (AllowedPos z))) :
      Q (.inl i) (.inr (.inl j)) = U.square q (.inl i) (.inr (.inl j)) :=
    eval_completed_update_original_ring a a' z φ v i (.inr (.inl j))
  have hfresh (i : Fin (schedule a a' z).length) (j : Fin d) :
      Q (.inl i) (.inr (.inr j)) = 0 := by
    change evalOverRing φ (completedPencil a a' z d) v (.inl i) (.inr (.inr j)) = 0
    simp [evalOverRing]
  have hup : Q.toBlocks₁₁ * V + Q.toBlocks₁₂ = 0 := by
    apply Matrix.ext
    rintro i (j | j)
    · change (∑ t, Q (.inl i) (.inl t) * U.sol q (.inl t) j) + Q (.inl i) (.inr (.inl j)) = 0
      simp only [hstep, hinput]
      rw [U.sum_update_solution]
      exact U.square_mul_sol q (.inl i) j
    · change (∑ t, Q (.inl i) (.inl t) * (0 : R)) + Q (.inl i) (.inr (.inr j)) = 0
      simp [hfresh]
  have hdown : Q.toBlocks₂₁ * V + Q.toBlocks₂₂ = J := by
    apply Matrix.ext
    rintro i (j | j)
    · exact eval_completed_observe_source_ring a a' z hz hz' φ v (e i) j
    · change (∑ t, Q (.inr i) (.inl t) * (0 : R)) + Q (.inr i) (.inr (.inr j)) =
        v (freshLetter a a' z (e i) j)
      simp only [mul_zero, Finset.sum_const_zero, zero_add]
      exact eval_completedPencil_observe_fresh_ring a a' z φ v (e i) j
  have hQ : Q * fromBlocks 1 V 0 1 = fromBlocks A 0 C J := by
    conv_lhs => rw [← fromBlocks_toBlocks Q]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, hup, hdown, A, C]
  exact hQ

end Ring

section DivisionRing

variable {k D : Type*} [DivisionRing k] [DivisionRing D]

/-- Reindex the evaluated completion as a square over a division ring. -/
noncomputable def completedSquare (φ : k →+* D) {d : ℕ}
    (v : CompletionLetter a a' z d → D)
    (e : Fin (Fintype.card (AllowedPos z)) ⊕ Fin d → LowerPos n) :
    Matrix (CompletionColumn a a' z d) (CompletionColumn a a' z d) D :=
  completedRingSquare a a' z φ v e

end DivisionRing

end Counting.Incidence
