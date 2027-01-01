module

public import SchubertCounting.Paper.CountingAnchorBlockPencil
public import SchubertCounting.Paper.CountingAnchorPencilColConv
public import SchubertCounting.Paper.CountingAnchorPencilColBlocks

/-!
# The blocks of `A(qZ)⁻¹` are the blocks of `P P_𝒜⁻¹`

The letters `x_i 𝐗_i` and `y_j 𝐘_jᵀ` act on `Mat_h(F) ≅ F^{h²}` with the first list on the second
tensor factor and the second list on the first one, so they are `Id_h ⊗ x_i 𝐗_i` and
`y_j 𝐘_j ⊗ Id_h`. The incidence operator at these letters is therefore the operator incidence
matrix `P = 𝓜` at the generic `q, 𝐗, 𝐘` of `K(𝐗, 𝐘)(q)`, with the two tensor factors
interchanged.

* `blockIncidence_apply`: the operator incidence matrix of the pencil is `𝓜`.
* `isUnit_blockSquare_coeff_iff`: `A(qZ)` is full exactly when `P_𝒜` is invertible.
* `qOutput_coeff`: `[ρ_p A(qZ)⁻¹ σ_a]` is the block `(P P_𝒜⁻¹)_{p,a}`, entry by entry.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Matrix MulOpposite Incidence OpTransfer CentralMultivar GaussSeries SkewFields
  VectorValuation OrderPrice BruhatIntervals.TypeA AnchorColumn
open scoped Kronecker

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "TF" => TensorGenField K (Fin g) (Fin r) h h
local notation "F" => CoeffField u v w K h
local notation "Lbl" => Label n d

/-- The entries of the letter `x_i 𝐗_i`. -/
theorem xOp_apply (i : Fin g) (p1 p2 q1 q2 : Fin h) :
    xOp u v w K h i (p1, p2) (q1, q2) =
      constantFraction ((1 : Matrix (Fin h) (Fin h) TF) p1 q1) *
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (blkVar u v w (.inl i)) 1) 1) *
        constantFraction (tensorGenericFirst K g r h h i p2 q2) :=
  ofPoly_single_mul _ _ _

/-- The entries of the letter `y_j 𝐘_jᵀ`. -/
theorem yOp_apply (j : Fin r) (p1 p2 q1 q2 : Fin h) :
    yOp u v w K h j (p1, p2) (q1, q2) =
      constantFraction (tensorGenericSecond K g r h h j p1 q1) *
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (blkVar u v w (.inr j)) 1) 1) *
        constantFraction ((1 : Matrix (Fin h) (Fin h) TF) p2 q2) :=
  ofPoly_single_mul _ _ _

/-- The left letters are `L_F^#`-letters at the generic `q, 𝐗` tensored with `1`. -/
theorem extendParams_xOp (j : ℕ) :
    extendParams (xOp u v w K h) j =
      kronRight (leftParams α ζ (coeffQ u v w K h) (coeffX u v w K h) j) := by
  by_cases hj : j < g
  · have hd : j < d := lt_of_lt_of_le hj (Nat.le_add_right _ _)
    have hq : coeffQ u v w K h ⟨j, hd⟩ =
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (blkVar u v w (.inl ⟨j, hj⟩)) 1) 1) := by
      rw [coeffQ, blkVar, finSumFinEquiv_apply_left]
      rfl
    rw [extendParams, dite_eq_left hj, leftParams, xPart, dite_eq_left ⟨hd, hj⟩, extendParams,
      dite_eq_left hj]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [xOp_apply]
    show _ = (1 : Matrix (Fin h) (Fin h) F) p1 q1 *
      (coeffQ u v w K h ⟨j, hd⟩ • coeffX u v w K h ⟨j, hj⟩) p2 q2
    rw [Matrix.smul_apply, smul_eq_mul, constantFraction_one_apply, hq, coeffX, Matrix.map_apply,
      mul_assoc]
  · rw [extendParams, dite_eq_right hj, leftParams, xPart, dite_eq_right (fun h' => hj h'.2),
      extendParams, dite_eq_right hj, one_smul, map_one]

/-- The right letters are transposed `L_G^#`-letters at the generic `q, 𝐘` tensored with `1`. -/
theorem extendParams_yOp (j : ℕ) :
    extendParams (yOp u v w K h) j =
      (rightParams α α′ ζ (coeffQ u v w K h) (coeffY u v w K h) j)ᵀ ⊗ₖ
        (1 : Matrix (Fin h) (Fin h) F) := by
  have hnum : d = g + r := rfl
  by_cases hj : j < r
  · have hd : g + j < d := by omega
    have hq : coeffQ u v w K h ⟨g + j, hd⟩ =
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (blkVar u v w (.inr ⟨j, hj⟩)) 1) 1) := by
      rw [coeffQ, blkVar, finSumFinEquiv_apply_right]
      rfl
    rw [extendParams, dite_eq_left hj, rightParams, yPart, dite_eq_left hd, extendParams,
      dite_eq_left hj, transpose_smul, transpose_transpose]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [yOp_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, constantFraction_one_apply,
      hq, coeffY, Matrix.map_apply]
    ring
  · rw [extendParams, dite_eq_right hj, rightParams, yPart, dite_eq_right (by omega),
      extendParams, dite_eq_right hj, one_smul, transpose_one, transpose_one, one_kronecker_one]

/-- **The operator incidence matrix of the pencil is `𝓜`** at the generic `q, 𝐗, 𝐘` of
`K(𝐗, 𝐘)(q)`, with the two tensor factors interchanged. -/
theorem blockIncidence_apply (e : LowerPos n) (f : AllowedPos ζ) (p q : Fin h × Fin h) :
    blockIncidence u v w K h e f p q =
      opIncidence α α′ ζ (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) (e, p.swap)
        (f, q.swap) := by
  have hx : extendParams (xOp u v w K h) =
      fun j => kronRight (leftParams α ζ (coeffQ u v w K h) (coeffX u v w K h) j) :=
    funext (extendParams_xOp u v w K h)
  have hy : extendParams (yOp u v w K h) = fun j =>
      (rightParams α α′ ζ (coeffQ u v w K h) (coeffY u v w K h) j)ᵀ ⊗ₖ
        (1 : Matrix (Fin h) (Fin h) F) :=
    funext (extendParams_yOp u v w K h)
  rw [blockIncidence, hx, hy, operator_kron]
  simp only [transpose_transpose, opIncidence, kroneckerMap_apply, transpose_apply, Prod.fst_swap,
    Prod.snd_swap]
  rfl

/-- The operator anchor matrix of the pencil, written as an ordinary matrix, is `P_𝒜` with the
two tensor factors interchanged. -/
theorem blockAnchor_flat (L : Lbl) :
    compRingEquiv _ _ F ((blockIncidence u v w K h).submatrix (anchorRows ζ L) id) =
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)).submatrix
        (swapIdx w h) (swapIdx w h) := by
  ext ⟨f, x⟩ ⟨f', y⟩
  rw [compRingEquiv_apply, comp_apply, submatrix_apply, submatrix_apply, blockIncidence_apply]
  rfl

/-- The operator anchor matrix of the pencil is invertible exactly when `P_𝒜` is. -/
theorem isUnit_blockAnchor_iff (L : Lbl) :
    IsUnit ((blockIncidence u v w K h).submatrix (anchorRows ζ L) id) ↔
      IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)) := by
  rw [← _root_.isUnit_map_iff (compRingEquiv _ _ F), blockAnchor_flat,
    UpdSystem.isUnit_submatrix_equiv_iff]

/-- **Fullness (Lemma 6.10).** `A(qZ)` is full exactly when `P_𝒜` is invertible over
`K(𝐗, 𝐘)(q)`. -/
theorem isUnit_blockSquare_coeff_iff (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) :
    IsUnit (qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L))) ↔
      IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)) := by
  rw [isUnit_blockSquare_iff hz hz', isUnit_blockAnchor_iff]

variable {u v w K h}

/-- `P_𝒜 P_𝒜⁻¹ = 1` when `P_𝒜` is invertible, after reindexing. -/
private theorem coeffAnchor_mul_inv (L : Lbl)
    (hB : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))) :
    (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)).submatrix
        (swapIdx w h) (swapIdx w h) *
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))⁻¹.submatrix
        (swapIdx w h) (swapIdx w h) = 1 := by
  have hd : IsUnit
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hB
  rw [submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hd, submatrix_one_equiv]

/-- The inverse of the operator anchor matrix of the pencil, written as an ordinary matrix, is
`P_𝒜⁻¹` with the two tensor factors interchanged. -/
theorem blockAnchor_inv_flat (L : Lbl)
    (V : (Matrix (AllowedPos ζ) (AllowedPos ζ) (Matrix (Fin h × Fin h) (Fin h × Fin h) F))ˣ)
    (hV : V.val = (blockIncidence u v w K h).submatrix (anchorRows ζ L) id) :
    compRingEquiv _ _ F (V⁻¹).val =
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))⁻¹.submatrix
        (swapIdx w h) (swapIdx w h) := by
  have hB := (isUnit_blockAnchor_iff u v w K h L).1 (hV ▸ V.isUnit)
  have hY : compRingEquiv _ _ F V.val =
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)).submatrix
        (swapIdx w h) (swapIdx w h) := by
    rw [hV]
    exact blockAnchor_flat u v w K h L
  have h1 : compRingEquiv _ _ F (V⁻¹).val * compRingEquiv _ _ F V.val = 1 := by
    rw [← map_mul, V.inv_mul, map_one]
  rw [hY] at h1
  rw [← mul_one (compRingEquiv _ _ F (V⁻¹).val), ← coeffAnchor_mul_inv L hB,
    ← mul_assoc, h1, one_mul]

/-- The blocks of `P P_𝒜⁻¹` in the pencil, with the two tensor factors interchanged. -/
theorem blockInverse_apply (L : Lbl)
    (V : (Matrix (AllowedPos ζ) (AllowedPos ζ) (Matrix (Fin h × Fin h) (Fin h × Fin h) F))ˣ)
    (hV : V.val = (blockIncidence u v w K h).submatrix (anchorRows ζ L) id) (p : LowerPos n)
    (f : AllowedPos ζ) (x y : Fin h × Fin h) :
    (blockIncidence u v w K h * (V⁻¹).val) p f x y =
      opCoeff u v w K h L (p, x.swap) (f, y.swap) := by
  have hinv := blockAnchor_inv_flat L V hV
  have hent (f' : AllowedPos ζ) (z : Fin h × Fin h) : (V⁻¹).val f' f z y =
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))⁻¹
        (f', z.swap) (f, y.swap) := by
    have := congrFun (congrFun hinv (f', z)) (f, y)
    rw [compRingEquiv_apply, comp_apply] at this
    exact this
  rw [Matrix.mul_apply, Matrix.sum_apply, opCoeff, Matrix.mul_apply]
  simp only [Matrix.mul_apply, hent, blockIncidence_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f' _ => ?_
  exact (Equiv.prodComm (Fin h) (Fin h)).sum_comp (fun z' =>
    opIncidence α α′ ζ (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) (p, x.swap)
      (f', z') *
    (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))⁻¹ (f', z')
      (f, y.swap))

local notation "Ix" => ((Fin (blockSize u v w) × Fin h) × Fin h)

/-- **The blocks of `A(qZ)⁻¹` (Lemma 6.10).** `[ρ_p A(qZ)⁻¹ σ_a]` is the block `(P P_𝒜⁻¹)_{p,a}`,
the entry in position `((b₁, a₁), (b₂, a₂))` being the entry of `(P P_𝒜⁻¹)_{p,a}` in position
`((a₁, b₁), (a₂, b₂))`. -/
theorem qOutput_coeff (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) (Q : (Matrix Ix Ix F)ˣ)
    (hQ : Q.val = qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)))
    (p : LowerPos n) (a : AllowedPos ζ) (b₁ a₁ b₂ a₂ : Fin h) :
    qOutput K h (blockRow u v w K p) (blockColumn u v w K a) (Q⁻¹).val
      (((), b₁), a₁) (((), b₂), a₂) = opCoeff u v w K h L (p, (a₁, b₁)) (a, (a₂, b₂)) := by
  have hV : IsUnit ((blockIncidence u v w K h).submatrix (anchorRows ζ L) id) :=
    (isUnit_blockSquare_iff hz hz' L).1 (hQ ▸ Q.isUnit)
  rw [qOutput_block hz hz' L Q hQ hV.unit hV.unit_spec, blockInverse_apply L hV.unit hV.unit_spec]
  rfl

end

end Counting.AnchorBlock
