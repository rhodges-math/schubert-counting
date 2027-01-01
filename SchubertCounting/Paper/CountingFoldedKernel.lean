module

public import SchubertCounting.Paper.CountingRankEvalDomainFactor
public import SchubertCounting.Paper.CountingRankLatBasic

/-! # Coordinates of the cyclic action on a right kernel -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {D n : Type*} [DivisionRing D] [Fintype n]

private theorem foldedBasisRange {R : Type*} [DivisionRing R]
    (K : Submodule Rᵐᵒᵖ (n → R)) :
    ∃ X : Matrix n (Fin (finrank Rᵐᵒᵖ K)) R,
      Function.Injective (mulVecRight X) ∧ LinearMap.range (mulVecRight X) = K := by
  let b := Module.finBasis Rᵐᵒᵖ K
  let r := finrank Rᵐᵒᵖ K
  let e : (Fin r → R) ≃ₗ[Rᵐᵒᵖ] K :=
    (LinearEquiv.piCongrRight fun _ => opEquivSelf (E := R)).trans b.equivFun.symm
  let F := K.subtype.comp e.toLinearMap
  let X := linMat F
  have hX (v : Fin r → R) : mulVecRight X v = (e v : n → R) := linMat_mulVec F v
  refine ⟨X, ?_, ?_⟩
  · intro v w h
    rw [hX, hX] at h
    exact e.injective (Subtype.ext h)
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      rw [hX]
      exact (e v).2
    · intro hw
      exact ⟨e.symm ⟨w, hw⟩, by rw [hX, e.apply_symm_apply]⟩

/-- A basis of the right kernel expresses the cyclic action by a square matrix followed by
the coefficient map. -/
theorem foldedKernel_intertwiner (ρ : D →+* D) (B J : Matrix n n (Laur D))
    (hB : B * J = J * B.map (mapL ρ)) :
    ∃ (X : Matrix n (Fin (rightNullity B)) (Laur D))
      (C : Matrix (Fin (rightNullity B)) (Fin (rightNullity B)) (Laur D)),
      Function.Injective (mulVecRight X) ∧ J * X.map (mapL ρ) = X * C := by
  obtain ⟨X, hInj, hRange⟩ := foldedBasisRange (rightKer B)
  have hBX : B * X = 0 := by
    refine matrix_eq_of_mulVec fun v => ?_
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    have hv := LinearMap.mem_range_self (mulVecRight X) v
    have he := congrArg (fun S : Submodule (Laur D)ᵐᵒᵖ (n → Laur D) => mulVecRight X v ∈ S) hRange
    exact mem_rightKer.mp (he.mp hv)
  let Y := J * X.map (mapL ρ)
  have hBY : B * Y = 0 := by
    change B * (J * X.map (mapL ρ)) = 0
    rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.map_mul, hBX,
      Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
  have hY (j : Fin (finrank (Laur D)ᵐᵒᵖ (rightKer B))) :
      ∃ v, mulVecRight X v = Y.col j := by
    apply LinearMap.mem_range.mp
    rw [hRange, mem_rightKer, ← Matrix.col_mul_eq_mulVec_col, hBY]
    rfl
  let C := Matrix.of fun i j => (Classical.choose (hY j)) i
  refine ⟨X, C, hInj, ?_⟩
  change Y = X * C
  refine Matrix.ext fun i j => ?_
  exact (congrFun (Classical.choose_spec (hY j)) i).symm

end Counting
