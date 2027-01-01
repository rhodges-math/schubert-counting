module

public import SchubertCounting.Paper.CountingAnchorPencilColGeneric

/-!
# The blocks of `C = 𝐌 (𝐌_𝒜)⁻¹` in the pencil of Lemma 6.10

Written as an ordinary matrix, the operator anchor matrix `𝐌_𝒜` of the pencil is the image of
`𝐌_𝒜` over `K(q, 𝐗, 𝐘)` with the two tensor factors interchanged. Hence it is invertible
exactly when `𝐌_𝒜` is, and then its inverse is the image of `(𝐌_𝒜)⁻¹` over `K(q, 𝐗, 𝐘)`.

* `baseC`: `C = 𝐌 (𝐌_𝒜)⁻¹` over `K(q, 𝐗, 𝐘)`.
* `isUnit_colAnchor_iff`: the operator anchor matrix of the pencil is invertible exactly when
  `𝐌_𝒜` is invertible over `K(q, 𝐗, 𝐘)`.
* `colAnchor_inv_flat`: the inverse of the operator anchor matrix is the image of `(𝐌_𝒜)⁻¹`
  with the two tensor factors interchanged.
-/

@[expose] public section

namespace Counting.AnchorColumn

open Matrix MvPolynomial Incidence OpTransfer CentralMultivar GaussSeries SkewFields
  VectorValuation OrderPrice BruhatIntervals.TypeA

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Idx" => ChartAnchorVar u v w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "TF" => TensorGenField K (Fin (g + M)) (Fin r) h h
local notation "F" => Frac TF Idx
local notation "Lbl" => Label n d

/-- `C = 𝐌 (𝐌_𝒜)⁻¹` over `K(q, 𝐗, 𝐘)`. -/
def baseC (L : Lbl) :
    Matrix (LowerPos n × (Fin h × Fin h)) (AllowedPos ζ × (Fin h × Fin h)) (BaseField u v w K h) :=
  baseIncidence u v w K h * (baseAnchor u v w K h L)⁻¹

/-- The reindexing of the blocks interchanging the two tensor factors. -/
def swapIdx : AllowedPos ζ × (Fin h × Fin h) ≃ AllowedPos ζ × (Fin h × Fin h) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

/-- The operator anchor matrix of the pencil, written as an ordinary matrix, is the image of
`𝐌_𝒜` with the two tensor factors interchanged. -/
theorem colAnchor_flat (L : Lbl) :
    compRingEquiv _ _ F ((colIncidence u v w K h).submatrix (anchorRows ζ L) id) =
      ((baseAnchor u v w K h L).map (toPencil u v w K h)).submatrix (swapIdx w h)
        (swapIdx w h) := by
  ext ⟨f, x⟩ ⟨f', y⟩
  rw [compRingEquiv_apply, comp_apply, submatrix_apply, submatrix_apply, Matrix.map_apply,
    colIncidence_apply, opIncidence_pencil]
  rfl

/-- **Fullness at the operators.** The operator anchor matrix of the pencil is invertible exactly
when `𝐌_𝒜` is invertible over `K(q, 𝐗, 𝐘)`. -/
theorem isUnit_colAnchor_iff (L : Lbl) :
    IsUnit ((colIncidence u v w K h).submatrix (anchorRows ζ L) id) ↔
      IsUnit (baseAnchor u v w K h L) := by
  rw [← _root_.isUnit_map_iff (compRingEquiv _ _ F), colAnchor_flat,
    UpdSystem.isUnit_submatrix_equiv_iff]
  exact isUnit_matrix_map_divisionRing (toPencil u v w K h) _

variable {u v w K h}

/-- The inverse of the operator anchor matrix of the pencil, written as an ordinary matrix, is
the image of `(𝐌_𝒜)⁻¹` with the two tensor factors interchanged. -/
theorem colAnchor_inv_flat (L : Lbl)
    (V : (Matrix (AllowedPos ζ) (AllowedPos ζ) (Matrix (Fin h × Fin h) (Fin h × Fin h) F))ˣ)
    (hV : V.val = (colIncidence u v w K h).submatrix (anchorRows ζ L) id) :
    compRingEquiv _ _ F (V⁻¹).val =
      (((baseAnchor u v w K h L)⁻¹).map (toPencil u v w K h)).submatrix (swapIdx w h)
        (swapIdx w h) := by
  have hB : IsUnit (baseAnchor u v w K h L) :=
    (isUnit_colAnchor_iff u v w K h L).1 (hV ▸ V.isUnit)
  have hY : compRingEquiv _ _ F V.val =
      ((baseAnchor u v w K h L).map (toPencil u v w K h)).submatrix (swapIdx w h)
        (swapIdx w h) := by
    rw [hV]
    exact colAnchor_flat u v w K h L
  have h1 : compRingEquiv _ _ F (V⁻¹).val * compRingEquiv _ _ F V.val = 1 := by
    rw [← map_mul, V.inv_mul, map_one]
  have h3 : ((baseAnchor u v w K h L).map (toPencil u v w K h)).submatrix (swapIdx w h)
      (swapIdx w h) * (((baseAnchor u v w K h L)⁻¹).map (toPencil u v w K h)).submatrix
        (swapIdx w h) (swapIdx w h) = 1 := by
    rw [submatrix_mul_equiv, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB), Matrix.map_one _ (map_zero _)
      (map_one _), submatrix_one_equiv]
  rw [hY] at h1
  rw [← mul_one (compRingEquiv _ _ F (V⁻¹).val), ← h3, ← mul_assoc, h1, one_mul]

end

end Counting.AnchorColumn
