module

public import SchubertCounting.Paper.CountingOpTransferIncidence
public import SchubertCounting.Paper.CountingIncMapMatrix

/-! # (5.35): the blocks of a solution from its anchor blocks

Let `G = L_F^# S (L_G^#)⁻¹`, where `S` is supported on the positions `I` retained by `pr_w`. The
anchor blocks of `G` are `vec_M((G_a)_{a ∈ 𝒜}) = 𝓜_𝒜 vec_M(S)`, and all its lower triangular
blocks are `vec_N(G) = 𝓜 vec_M(S)`. When the operator anchor matrix `𝓜_𝒜` is invertible,
eliminating `S` gives, block row by block row,
`vec(G_p) = Σ_{a ∈ 𝒜} (𝓜 (𝓜_𝒜)⁻¹)_{p,a} vec(G_a)`.

Over a field `K`, take `𝔄 = Mat_h(K)` and the basis `ℬ` of matrix units `E_ij` in lexicographic
order, so that `coord_ℬ = vec`.

* `matUnits`: the basis `ℬ`; `coordB_matUnits`: `coord_ℬ = vec`.
* `opIncidence_eq_incMatrix`: `𝓜` is the incidence matrix of Definition 2.15 for `L_F^#`,
  `L_G^#` and `ℬ`, and `𝓜_𝒜` is its block rows at `𝒜`.
* `generic_anchors`: **(5.35)**, from Lemma 2.16 (iii) with `I = 𝒜`.
* `generic_anchors_op`: (5.35) for the matrix `𝓜` over a commutative ring.
-/

@[expose] public section

namespace Counting.OpTransfer

open Matrix Incidence IncMap

variable {n h : ℕ} {R : Type*} [CommRing R] (a a' z : Equiv.Perm (Fin n)) {d : ℕ}

/-- (5.35) over a commutative ring. If `𝓜_𝒜` is invertible, every solution
`G = L_F^# S (L_G^#)⁻¹` of the incidence equation, with `S` supported on `I`, satisfies
`vec(G_p) = Σ_{a ∈ 𝒜} (𝓜 (𝓜_𝒜)⁻¹)_{p,a} vec(G_a)` at every lower triangular position `p`. -/
theorem generic_anchors_op (L : Label n d) (q : Fin d → R)
    (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (s : AllowedPos z → Matrix (Fin h) (Fin h) R) (hA : IsUnit (opAnchor a a' z L q X Y)) :
    vecBlocks (fun p : LowerPos n => opOutput a a' z q X Y s p.row p.col) =
      (opIncidence a a' z q X Y * (opAnchor a a' z L q X Y)⁻¹) *ᵥ
        vecBlocks (fun f : AllowedPos z =>
          opOutput a a' z q X Y s (anchorRows z L f).row (anchorRows z L f).col) := by
  have hdet : IsUnit (opAnchor a a' z L q X Y).det := (isUnit_iff_isUnit_det _).mp hA
  have hv : vecBlocks (fun f : AllowedPos z =>
      opOutput a a' z q X Y s (anchorRows z L f).row (anchorRows z L f).col) =
      opAnchor a a' z L q X Y *ᵥ vecBlocks s := by
    funext x
    obtain ⟨f, i, j⟩ := x
    exact (opAnchor_mulVec a a' z L q X Y s f i j).symm
  rw [hv, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  exact vecBlocks_opOutput a a' z q X Y s

section Field

variable {K : Type*} [Field K]

/-- **The basis `ℬ` of `Mat_m(F)`**: the matrix units `E_ij` in lexicographic order. -/
noncomputable abbrev matUnits (F : Type*) [Field F] (m : ℕ) :
    Module.Basis (Fin m × Fin m) F (Matrix (Fin m) (Fin m) F) :=
  Matrix.stdBasis F (Fin m) (Fin m)

/-- The coordinates in the matrix units are the entries. -/
theorem matUnits_repr (A : Matrix (Fin h) (Fin h) K) (i j : Fin h) :
    (matUnits K h).repr A (i, j) = A i j := by
  rw [matUnits, Matrix.stdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.repr_reindex_apply]
  simp

/-- **`coord_ℬ = vec`**: the coordinates of a tuple of `h × h` matrices in the matrix units list
the entries of each matrix row by row. -/
theorem coordB_matUnits {ι : Type*} (s : ι → Matrix (Fin h) (Fin h) K) :
    coordB (matUnits K h) ι s = vecBlocks s := by
  funext x
  obtain ⟨i, k, l⟩ := x
  exact matUnits_repr _ k l

/-- The inverse of `L_G^#` in the ring `Mat_n(Mat_h(K))` is `(L_G^#)⁻¹`. -/
theorem ringInverse_opRight (q : Fin d → K)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K) :
    Ring.inverse (opRight a a' z q Y) = opRightInv a a' z q Y :=
  Ring.inverse_unit ⟨_, _, opRight_mul_opRightInv a a' z q Y, opRightInv_mul_opRight a a' z q Y⟩

/-- **`𝓜` is the incidence matrix `Inc` of Definition 2.15** for `𝔄 = Mat_h(K)`, the matrices
`L_F^#`, `L_G^#` and the basis `ℬ` of matrix units. -/
theorem opIncidence_eq_incMatrix (q : Fin d → K)
    (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K) :
    opIncidence a a' z q X Y =
      incMatrix (matUnits K h) z (opLeft a z q X) (opRight a a' z q Y) := by
  refine incMatrix_unique (matUnits K h) _ fun s => ?_
  rw [coordB_matUnits, coordB_matUnits, ← vecBlocks_opOutput]
  funext x
  obtain ⟨p, i, j⟩ := x
  change opOutput a a' z q X Y s p.row p.col i j =
    (opLeft a z q X * supportedMatrix s * Ring.inverse (opRight a a' z q Y)) p.row p.col i j
  rw [ringInverse_opRight]
  rfl

/-- `𝓜_𝒜` is the block rows of `Inc` at the anchors. -/
theorem opAnchor_eq_incRows (L : Label n d) (q : Fin d → K)
    (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K) :
    opAnchor a a' z L q X Y =
      incRows (anchorRows z L) (incMatrix (matUnits K h) z (opLeft a z q X) (opRight a a' z q Y)) :=
  by rw [opAnchor, ← opIncidence_eq_incMatrix]; rfl

/-- **(5.35).** Let `𝓜` be the incidence matrix of `L_F^#`, `L_G^#` in the basis of matrix
units. If its block rows `𝓜_𝒜` at the anchors are invertible, every solution
`G = L_F^# S (L_G^#)⁻¹` of the incidence equation, with `S` supported on `I`, satisfies
`vec(G_p) = Σ_{a ∈ 𝒜} (𝓜 (𝓜_𝒜)⁻¹)_{p,a} vec(G_a)` at every lower triangular position `p`. -/
theorem generic_anchors (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a') (L : Label n d)
    (q : Fin d → K) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K)
    (s : AllowedPos z → Matrix (Fin h) (Fin h) K)
    (hA : IsUnit (incRows (anchorRows z L)
      (incMatrix (matUnits K h) z (opLeft a z q X) (opRight a a' z q Y)))) :
    vecBlocks (fun p : LowerPos n => opOutput a a' z q X Y s p.row p.col) =
      (incMatrix (matUnits K h) z (opLeft a z q X) (opRight a a' z q Y) *
          (incRows (anchorRows z L)
            (incMatrix (matUnits K h) z (opLeft a z q X) (opRight a a' z q Y)))⁻¹) *ᵥ
        vecBlocks (fun f : AllowedPos z =>
          opOutput a a' z q X Y s (anchorRows z L f).row (anchorRows z L f).col) := by
  have hF : IsLowerUni (opLeft a z q X) := isLowerUni_shearX hz _
  have hG : IsLowerUni (opRight a a' z q Y) := isLowerUni_shearX hz' _
  have hm := (mem_range_incMap_iff (matUnits K h) hF hG (anchorRows z L)
    ((isUnit_iff_isUnit_det _).1 hA)
    (incMap K _ z _ _ hF hG (supported s))).1 ⟨_, rfl⟩
  rw [coordB_matUnits, coordB_matUnits] at hm
  have hlex : (fun p : LowerPos n => opOutput a a' z q X Y s p.row p.col) =
      lex K _ (incMap K _ z _ _ hF hG (supported s)) := by
    funext p
    change _ = (opLeft a z q X * supportedMatrix s * Ring.inverse (opRight a a' z q Y)) p.row p.col
    rw [ringInverse_opRight]
    rfl
  have hlexOn : (fun f : AllowedPos z =>
      opOutput a a' z q X Y s (anchorRows z L f).row (anchorRows z L f).col) =
      lexOn K _ (anchorRows z L) (incMap K _ z _ _ hF hG (supported s)) := by
    funext f
    change _ = (opLeft a z q X * supportedMatrix s * Ring.inverse (opRight a a' z q Y))
      (anchorRows z L f).row (anchorRows z L f).col
    rw [ringInverse_opRight]
    rfl
  rw [hlex, hlexOn]
  exact hm

end Field

end Counting.OpTransfer
