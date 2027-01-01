module

public import SchubertCounting.Paper.CountingSquareTestPencil
public import SchubertCounting.Paper.CountingFoldedOrbit
public import SchubertCounting.Paper.CountingFoldedSquareData

/-! # Specialization of the cyclic deformation

* `sqAffine`, `sqAffine_series`: the affine matrix `B₀ + z B₁` over `D(z)` and its expansion in
  `D((z))`.
* `sqSpecialize σ α Y β` are the specializations `T_i(β)` of the cyclic deformations, and
  `sqSpecialize_tensor`: `B(ξ) = ∑_i A_i ⊗ T_i(ξ)` is the wrapped pencil at the wrap value `ξ`.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Module Polynomial SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

section Bad

variable {D : Type*} [DivisionRing D] {n : ℕ}

/-- The affine matrix `B₀ + z B₁` over `D(z)`. -/
def sqAffine (B₀ B₁ : Matrix (Fin n) (Fin n) D) : Matrix (Fin n) (Fin n) (Frac D Unit) :=
  B₀.map (foldedFractionConst (D := D) (ι := Unit)) +
    (sqVar : Frac D Unit) • B₁.map (foldedFractionConst (D := D) (ι := Unit))

/-- The expansion of `B₀ + z B₁` in `D((z))`. -/
theorem sqAffine_series (B₀ B₁ : Matrix (Fin n) (Fin n) D) :
    (sqAffine B₀ B₁).map sqSeries = affZ B₀ B₁ := by
  refine Matrix.ext fun p q => ?_
  simp [sqAffine, affZ, sqSeries_const, sqSeries_var]

end Bad

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  {m l a q : ℕ}

/-- The specializations `T_i(β) ∈ Mat_h(M)` of the cyclic deformations at `z = β`. -/
def sqSpecialize (σ : L ≃ₐ[K] L) (α : L) (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (β : M) : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) M :=
  fun i => (sqDeform σ α (Y i)).map (eval₂RingHom (algebraMap L M) β)

variable {E₃ : Type*} [DivisionRing E₃] [Algebra L E₃] [Algebra M E₃] [IsScalarTower L M E₃]

omit [Algebra K M] in
/-- `B(ξ) = ∑_i A_i ⊗ T_i(ξ)` is the wrapped pencil at the wrap value `ξ`. -/
theorem sqSpecialize_tensor (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (A : Fin l → Matrix (Fin a) (Fin a) E₃)
    (ξ : M) :
    tensMat A (sqSpecialize σ α Y ξ) =
      foldedWrapPencil σ (sqDiagonals σ α Y) (algebraMap L E₃) A (algebraMap M E₃ ξ) := by
  rw [foldedWrapPencil, ← foldedBlocks_eq_tensMat]
  apply congrArg (fun U => flatMat (foldedBlocks A U))
  refine funext fun i => Matrix.ext fun p r => ?_
  have hc : cycV1 σ (sqDiagonals σ α Y i) = foldedConjugate σ α (Y i) :=
    (foldedConjugate_eq_cycV1 σ α hα hσ (Y i)).symm
  rw [foldedWrapped, hc, foldedConjugate_apply_coeff σ hσ α hα]
  simp only [sqSpecialize, Matrix.map_apply, sqDeform_apply]
  split_ifs <;>
    simp [IsScalarTower.algebraMap_apply L M E₃]

variable {E₁ E₂ : Type*} [DivisionRing E₁] [DivisionRing E₂] [Algebra L E₂]

end

end Counting
