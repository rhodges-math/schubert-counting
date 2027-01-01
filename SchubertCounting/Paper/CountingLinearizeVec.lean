module

public import SchubertCounting.Paper.CountingAnchorBlockCoeff

/-! # (6.8): the vectorized products

On `𝔄 = Mat_h(F)`, `F = K(𝐗, 𝐘)(q)`, the endomorphisms `s ↦ xᵢ 𝐗ᵢ s` and `s ↦ s yⱼ 𝐘ⱼᵀ` of
(6.7) are represented, in the coordinates `vec`, by the letters `xᵢ Zᵢ` and `yⱼ Z_{m_F+j}` of
the pencil (`xOp`, `yOp`).

The coordinates `vec s` are indexed by `(column, row)`: `(vec s)_{(c, r)} = s_{rc}`. In this
convention the two tensor factors of (6.8) are interchanged: `Zᵢ = Id_h ⊗ 𝐗ᵢ` and
`Z_{m_F+j} = 𝐘ⱼ ⊗ Id_h`.

* `vecC`: the coordinates `vec`.
* `kronRight_mulVec_vecC`: `vec(A s) = (Id_h ⊗ A) vec(s)`.
* `xOp_eq_smul`, `yOp_eq_smul`: the letters are `xᵢ (Id_h ⊗ 𝐗ᵢ)` and `yⱼ (𝐘ⱼ ⊗ Id_h)`.
* `vectorized_products`: **(6.8)**.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Matrix Incidence OpTransfer CentralMultivar GaussSeries SkewFields VectorValuation
  OrderPrice BruhatIntervals.TypeA AnchorColumn
open scoped Kronecker

noncomputable section

section Vec

variable {R : Type*} {h : ℕ}

/-- **The coordinates `vec s`** of an `h × h` matrix, indexed by `(column, row)`. -/
def vecC (s : Matrix (Fin h) (Fin h) R) : Fin h × Fin h → R := fun e => s e.2 e.1

/-- `vec` is additive. -/
theorem vecC_add [Add R] (s t : Matrix (Fin h) (Fin h) R) : vecC (s + t) = vecC s + vecC t := rfl

/-- `vec` of a finite sum. -/
theorem vecC_sum [AddCommMonoid R] {ι : Type*} (S : Finset ι) (s : ι → Matrix (Fin h) (Fin h) R) :
    vecC (∑ i ∈ S, s i) = ∑ i ∈ S, vecC (s i) := by
  funext e
  simp [vecC, Matrix.sum_apply, Finset.sum_apply]

/-- `vec(A s) = (Id_h ⊗ A) vec(s)`. -/
theorem kronRight_mulVec_vecC [CommRing R] (A s : Matrix (Fin h) (Fin h) R) :
    kronRight A *ᵥ vecC s = vecC (A * s) := by
  funext e
  change ((1 : Matrix (Fin h) (Fin h) R) ⊗ₖ A *ᵥ vecC s) e = (A * s) e.2 e.1
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    vecC, ite_mul, one_mul, zero_mul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp

end Vec

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "F" => CoeffField u v w K h

/-- The letter `xᵢ 𝐗ᵢ` acts as `Id_h ⊗ (xᵢ 𝐗ᵢ)`, the parameter of `L_F^#`. -/
theorem xOp_eq_kron (i : Fin g) :
    xOp u v w K h i = kronRight (leftParams α ζ (coeffQ u v w K h) (coeffX u v w K h) i) := by
  have h' := extendParams_xOp u v w K h i
  rwa [extendParams, dite_eq_left i.2] at h'

/-- The letter `yⱼ 𝐘ⱼᵀ` acts as `(yⱼ 𝐘ⱼᵀ)ᵀ ⊗ Id_h`, for the parameter of `L_G^#`. -/
theorem yOp_eq_kron (j : Fin r) :
    yOp u v w K h j = (rightParams α α′ ζ (coeffQ u v w K h) (coeffY u v w K h) j)ᵀ ⊗ₖ
      (1 : Matrix (Fin h) (Fin h) F) := by
  have h' := extendParams_yOp u v w K h j
  rwa [extendParams, dite_eq_left j.2] at h'

/-- The parameter `xᵢ 𝐗ᵢ` of `L_F^#`. -/
theorem leftParams_coeff (i : Fin g) :
    leftParams α ζ (coeffQ u v w K h) (coeffX u v w K h) i =
      coeffQ u v w K h (blkVar u v w (.inl i)) • coeffX u v w K h i := by
  have hd : i.val < numParams α α′ ζ := lt_of_lt_of_le i.2 (Nat.le_add_right _ _)
  rw [leftParams, xPart, dite_eq_left ⟨hd, i.2⟩, extendParams, dite_eq_left i.2]
  rfl

/-- The parameter `yⱼ 𝐘ⱼᵀ` of `L_G^#`. -/
theorem rightParams_coeff (j : Fin r) :
    rightParams α α′ ζ (coeffQ u v w K h) (coeffY u v w K h) j =
      coeffQ u v w K h (blkVar u v w (.inr j)) • (coeffY u v w K h j)ᵀ := by
  have hd : g + j.val < numParams α α′ ζ := by
    have := j.2
    rw [numParams]
    omega
  rw [rightParams, yPart, dite_eq_left hd, extendParams, dite_eq_left j.2]
  rfl

/-- **The letters of the pencil**: `xᵢ Zᵢ` with `Zᵢ = Id_h ⊗ 𝐗ᵢ`, and `yⱼ Z_{m_F+j}` with
`Z_{m_F+j} = 𝐘ⱼ ⊗ Id_h`. -/
theorem xOp_eq_smul (i : Fin g) :
    xOp u v w K h i = coeffQ u v w K h (blkVar u v w (.inl i)) •
      ((1 : Matrix (Fin h) (Fin h) F) ⊗ₖ coeffX u v w K h i) := by
  rw [xOp_eq_kron, leftParams_coeff]
  change (1 : Matrix (Fin h) (Fin h) F) ⊗ₖ _ = _
  ext p q
  simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The letter `yⱼ 𝐘ⱼᵀ` is `yⱼ (𝐘ⱼ ⊗ Id_h)`. -/
theorem yOp_eq_smul (j : Fin r) :
    yOp u v w K h j = coeffQ u v w K h (blkVar u v w (.inr j)) •
      (coeffY u v w K h j ⊗ₖ (1 : Matrix (Fin h) (Fin h) F)) := by
  rw [yOp_eq_kron, rightParams_coeff, transpose_smul, transpose_transpose]
  ext p q
  simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The letter `xᵢ Zᵢ` represents `s ↦ xᵢ 𝐗ᵢ s`. -/
theorem xOp_mulVec_vecC (i : Fin g) (s : Matrix (Fin h) (Fin h) F) :
    xOp u v w K h i *ᵥ vecC s =
      vecC (leftParams α ζ (coeffQ u v w K h) (coeffX u v w K h) i * s) := by
  rw [xOp_eq_kron, kronRight_mulVec_vecC]

/-- The letter `yⱼ Z_{m_F+j}` represents `s ↦ s yⱼ 𝐘ⱼᵀ`. -/
theorem yOp_mulVec_vecC (j : Fin r) (s : Matrix (Fin h) (Fin h) F) :
    yOp u v w K h j *ᵥ vecC s =
      vecC (s * rightParams α α′ ζ (coeffQ u v w K h) (coeffY u v w K h) j) := by
  rw [yOp_eq_kron]
  funext e
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    vecC, mul_ite, mul_one, mul_zero, Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact mul_comm (G := CoeffField u v w K h) _ _

/-- **(6.8).** `vec(xᵢ 𝐗ᵢ s) = xᵢ Zᵢ vec(s)` and `vec(s yⱼ 𝐘ⱼᵀ) = yⱼ Z_{m_F+j} vec(s)`, with
`Zᵢ = Id_h ⊗ 𝐗ᵢ` and `Z_{m_F+j} = 𝐘ⱼ ⊗ Id_h` in the coordinates `vecC`. -/
theorem vectorized_products (s : Matrix (Fin h) (Fin h) F) (i : Fin g) (j : Fin r) :
    vecC ((coeffQ u v w K h (blkVar u v w (.inl i)) • coeffX u v w K h i) * s) =
        (coeffQ u v w K h (blkVar u v w (.inl i)) •
          ((1 : Matrix (Fin h) (Fin h) F) ⊗ₖ coeffX u v w K h i)) *ᵥ vecC s ∧
      vecC (s * (coeffQ u v w K h (blkVar u v w (.inr j)) • (coeffY u v w K h j)ᵀ)) =
        (coeffQ u v w K h (blkVar u v w (.inr j)) •
          (coeffY u v w K h j ⊗ₖ (1 : Matrix (Fin h) (Fin h) F))) *ᵥ vecC s := by
  rw [← xOp_eq_smul, ← yOp_eq_smul, xOp_mulVec_vecC, yOp_mulVec_vecC, leftParams_coeff,
    rightParams_coeff]
  exact ⟨rfl, rfl⟩

end

end Counting.AnchorBlock
