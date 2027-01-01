module

public import SchubertCounting.Paper.CountingLetterRankTensor
public import SchubertCounting.Paper.CountingRankRoundMain

/-! # Rank bounds for rectangular tensor substitutions

Embed a rectangular pencil as the only populated block of a square pencil.
Padding does not change its generic rank, and its tensor substitution appears
as a submatrix of the substituted square.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields Module

noncomputable section

variable {E S T ι m n G : Type*} [DivisionRing E] [DivisionRing S] [DivisionRing T]
  [Group G] [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] {h : ℕ}

private def squarePad {E m n : Type*} [Zero E] (A : Matrix m n E) : Matrix (m ⊕ n) (m ⊕ n) E :=
  fromBlocks 0 A 0 0

private theorem rightRank_squarePad (A : Matrix m n E) : rightRank (squarePad A) = rightRank A := by
  let lift : (m → E) →ₗ[Eᵐᵒᵖ] ((m ⊕ n) → E) :=
    { toFun v := Sum.elim v 0
      map_add' v w := by funext x; cases x <;> simp
      map_smul' c v := by funext x; cases x <;> simp }
  have hinj : Function.Injective lift := fun x y he => funext fun i => congrFun he (Sum.inl i)
  have hmul (v : (m ⊕ n) → E) : (squarePad A) *ᵥ v = lift (A *ᵥ (v ∘ Sum.inr)) := by
    rw [squarePad, fromBlocks_mulVec]
    simp only [zero_mulVec, zero_add, add_zero]
    rfl
  have hr : LinearMap.range (mulVecRight (squarePad A)) =
      (LinearMap.range (mulVecRight A)).map lift := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨v ∘ Sum.inr, rfl⟩, (hmul v).symm⟩
    · rintro ⟨w, ⟨v, rfl⟩, rfl⟩
      refine ⟨Sum.elim 0 v, ?_⟩
      exact hmul (Sum.elim 0 v)
  rw [rightRank, hr, ← (Submodule.equivMapOfInjective lift hinj _).finrank_eq]
  rfl

private theorem rightRank_submatrix_equiv {D x y : Type*} [DivisionRing D] [Fintype x] [Fintype y]
    (A : Matrix x x D) (e : y ≃ x) : rightRank (A.submatrix e e) = rightRank A := by
  refine le_antisymm (rightRank_submatrix_le A e e) ?_
  have h := rightRank_submatrix_le (A.submatrix e e) e.symm e.symm
  have he : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rwa [he] at h

/-- The central tensor rank bound applies to arbitrary rectangular affine pencils. -/
theorem letterTensor_rect_rank_le {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (ψ : E →+* T) (C : Option ι → Matrix m n E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) (hY : ∀ f p q c, Commute (Y f p q) (ψ c)) :
    rightRank (divisionPencilTensor ψ C Y) ≤ rightRank (F.pencil C) * h := by
  classical
  let e := (Fintype.equivFin (m ⊕ n)).symm
  let B := fun f => (squarePad (C f)).submatrix e e
  let row : m × Fin h → Fin (Fintype.card (m ⊕ n)) × Fin h := fun p => (e.symm (Sum.inl p.1), p.2)
  let col : n × Fin h → Fin (Fintype.card (m ⊕ n)) × Fin h := fun p => (e.symm (Sum.inr p.1), p.2)
  have hB : F.pencil B = (squarePad (F.pencil C)).submatrix e e := by
    have hZ : F.pencil (fun f => squarePad (C f)) = squarePad (F.pencil C) := by
      ext (p | p) (q | q) <;> simp [LetterCoefficients.pencil, evalDivisionPencil, squarePad]
    exact Matrix.ext fun p q => congrFun (congrFun hZ (e p)) (e q)
  have hT : (divisionPencilTensor ψ B Y).submatrix row col = divisionPencilTensor ψ C Y := by
    ext p q
    simp only [divisionPencilTensor, Matrix.submatrix_apply, B, row, col,
      Equiv.apply_symm_apply, squarePad, fromBlocks_apply₁₂]
  have hr := rightRank_submatrix_le (divisionPencilTensor ψ B Y) row col
  rw [hT] at hr
  have hu := letterTensor_rank_le F ψ B Y hY
  rw [hB, rightRank_submatrix_equiv, rightRank_squarePad] at hu
  exact hr.trans hu

end

end Counting
