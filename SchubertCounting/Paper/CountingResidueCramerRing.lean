import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The Cramer graph over a commutative ring -/

namespace Counting

open Matrix

variable {R ι τ : Type*} [CommRing R] [Fintype τ] [DecidableEq τ]

/-- When the anchor determinant is a unit, Cramer's rule reconstructs the solution
uniquely from the anchor rows. The remaining equations are the cleared Cramer equations. -/
theorem cramerGraph_ring_iff (M : Matrix ι τ R) (J : τ → ι) (g : ι → R)
    (h : IsUnit (M.submatrix J id).det) :
    (∃! s : τ → R, g = M *ᵥ s) ↔
      ∀ i : ι, i ∉ Set.range J →
        (M.submatrix J id).det * g i =
          ((M * (M.submatrix J id).adjugate) *ᵥ (g ∘ J)) i := by
  let B := M.submatrix J id
  let G := g ∘ J
  let s := B⁻¹ *ᵥ G
  have hNum : B.det • (M *ᵥ s) = (M * B.adjugate) *ᵥ G := by
    dsimp only [s]
    rw [mulVec_mulVec, inv_def, Matrix.mul_smul, smul_mulVec, smul_smul,
      Ring.mul_inverse_cancel _ h, one_smul]
  have hAnchors (j : τ) : (M *ᵥ s) (J j) = g (J j) := by
    change (B *ᵥ B⁻¹ *ᵥ G) j = G j
    rw [mulVec_mulVec, mul_nonsing_inv B h, one_mulVec]
  have hUnique (x : τ → R) (hx : g = M *ᵥ x) : x = s := by
    have hG : G = B *ᵥ x := funext fun j => congrFun hx (J j)
    change x = B⁻¹ *ᵥ G
    rw [hG, mulVec_mulVec, nonsing_inv_mul B h, one_mulVec]
  constructor
  · rintro ⟨x, hx, -⟩ i _
    have he : g = M *ᵥ s := hx.trans (congrArg (fun y => M *ᵥ y) (hUnique x hx))
    exact (congrArg (fun y => B.det * y) (congrFun he i)).trans (congrFun hNum i)
  · intro hEq
    refine ⟨s, ?_, hUnique⟩
    funext i
    by_cases hi : i ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hi
      exact (hAnchors j).symm
    · apply h.mul_left_cancel
      exact (hEq i hi).trans (congrFun hNum i).symm

end Counting
