module

public import SchubertCounting.Paper.CountingAnchorPencilColPencil
public import SchubertCounting.Paper.CountingOpCoeffField

/-!
# The update pencil of Lemma 6.10 at the operators `qZ`

Index the operators by the Deodhar parameters: `𝐗_i` by `x_i = q_i` and `𝐘_j` by
`y_j = q_{ℓ(v) + j}`. The letters `qZ` are then `x_i 𝐗_i` and `y_j 𝐘_jᵀ`, with entries in the
field `K(𝐗, 𝐘)(q)` of Proposition 5.36. The update pencil `A` of Lemma 6.10 is the update square
of the `M` anchor equations: its unknowns are the initial blocks and one block for each block
update, and its equations are those of the updates and the anchor equations. Written with the
indices `0, …, s - 1`, it gives `A(qZ)`.

* `blkVar`: the Deodhar parameter of each operator.
* `blockCoeffs`: the coefficient matrices of the pencil `A`.
* `blockIncidence`: the operator incidence matrix at `x_i 𝐗_i` and `y_j 𝐘_jᵀ`.
* `isUnit_blockSquare_iff`: `A(qZ)` is full exactly when the operator anchor matrix at these
  operators is invertible.
* `blockRow`, `blockColumn`: the rows `ρ_p` and the columns `σ_a`.
* `qOutput_block`: `ρ_p A(qZ)⁻¹ σ_a` is the block `(P P_𝒜⁻¹)_{p,a}` at these operators.
-/

@[expose] public section

namespace Counting.AnchorBlock

open CentralMultivar GaussSeries Incidence Matrix SkewFields VectorValuation OrderPrice
  BruhatIntervals.TypeA AnchorColumn

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "Sch" => schedule α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)

/-- **The Deodhar parameter of each operator**: `q_i` for `𝐗_i` and `q_{ℓ(v) + j}` for
`𝐘_j`. -/
def blkVar : Fin g ⊕ Fin r → Fin d := finSumFinEquiv

/-- The size `s = |S| + M` of the pencil: the update unknowns and the initial unknowns. -/
abbrev blockSize : ℕ := (Sch).length + M

/-- **The affine update pencil `A` of Lemma 6.10**, with the indices `0, …, s - 1`. -/
def blockCoeffs (K : Type) [Field K] (obs : Fin M → LowerPos n) (l : Option (Fin g ⊕ Fin r)) :
    Matrix (Fin (blockSize u v w)) (Fin (blockSize u v w)) K :=
  (rowSquarePencil α α′ ζ obs l).submatrix (rowIdx u v w) (rowIdx u v w)

/-- The size of the pencil is at most `M + n d`. -/
theorem blockSize_le : blockSize u v w ≤ M + n * d := by
  have h := anchorPencil_size_le α α′ ζ
  simp only [Fintype.card_sum, Fintype.card_fin, add_zero] at h
  exact h

variable (K : Type) [Field K] (h : ℕ)

local notation "TF" => TensorGenField K (Fin g) (Fin r) h h
local notation "F" => Frac TF (Fin d)
local notation "Blk" => Matrix (Fin h × Fin h) (Fin h × Fin h) F
local notation "Ix" => ((Fin (blockSize u v w) × Fin h) × Fin h)

/-- The row `ρ_p` selecting the original unknown `G_p`. -/
def blockRow (p : LowerPos n) : Fin (blockSize u v w) → K :=
  fun i => anchorRow α α′ ζ p (rowIdx u v w i)

/-- The column `σ_a` selecting the anchor equation `G_a = T_a`. -/
def blockColumn (a : AllowedPos ζ) : Fin (blockSize u v w) → K :=
  fun j => anchorColumn α α′ ζ ((allowedNumber ζ).symm a) (rowIdx u v w j)

/-- The operators `x_i 𝐗_i` of the first chart. -/
def xOp (i : Fin g) : Blk := qLetter K h (blkVar u v w) (.inl i)

/-- The operators `y_j 𝐘_jᵀ` of the second chart. -/
def yOp (j : Fin r) : Blk := qLetter K h (blkVar u v w) (.inr j)

/-- **The operator incidence matrix** at the operators `x_i 𝐗_i` and `y_j 𝐘_jᵀ`. -/
def blockIncidence : Matrix (LowerPos n) (AllowedPos ζ) Blk :=
  operator α α′ ζ (extendParams (xOp u v w K h)) (extendParams (yOp u v w K h))

/-- The pencil at the operators is the update square at `x_i 𝐗_i` and `y_j 𝐘_jᵀ`. -/
theorem qPencil_blockCoeffs (obs : Fin M → LowerPos n) :
    qPencil K h (blkVar u v w) (blockCoeffs u v w K obs) =
      (rowSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h)).submatrix (rowIdx u v w)
        (rowIdx u v w) := by
  rw [← eval_rowSquarePencil_ring α α′ ζ (blockConst K h) obs]
  refine Matrix.ext fun i j => ?_
  simp only [qPencil, evalOverRing, blockCoeffs, Matrix.submatrix_apply]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rcases l with i | i <;> rfl

/-- `A(qZ)` as an ordinary matrix is the flattened update square. -/
theorem qSquare_blockCoeffs (obs : Fin M → LowerPos n) :
    qSquare K h (blkVar u v w) (blockCoeffs u v w K obs) =
      (compRingEquiv _ _ _ ((rowSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h)).submatrix
        (rowIdx u v w) (rowIdx u v w))).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) := by
  rw [qSquare, qPencil_blockCoeffs]
  rfl

/-- `A(qZ)` is full iff the update square is invertible. -/
theorem isUnit_qSquare_blockCoeffs_iff (obs : Fin M → LowerPos n) :
    IsUnit (qSquare K h (blkVar u v w) (blockCoeffs u v w K obs)) ↔
      IsUnit (rowSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h)) := by
  rw [qSquare_blockCoeffs, UpdSystem.isUnit_submatrix_equiv_iff,
    _root_.isUnit_map_iff (compRingEquiv _ _ F), UpdSystem.isUnit_submatrix_equiv_iff]

/-- Entries of `u P v`, for a matrix `P` of blocks written as an ordinary matrix. -/
theorem blockOutput_apply {s : ℕ} (u' v' : Fin s → K)
    (P : Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) F) (b₁ a₁ b₂ a₂ : Fin h) :
    qOutput K h u' v' P (((), b₁), a₁) (((), b₂), a₂) =
      ∑ i, ∑ j, constantFraction (algebraMap K TF (u' i)) * P ((i, b₁), a₁) ((j, b₂), a₂) *
        constantFraction (algebraMap K TF (v' j)) := by
  simp only [qOutput, Matrix.mul_apply, rankKronR, replicateRow_apply, replicateCol_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.comp_apply, RingHom.comp_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- Entries of a scalar sandwich of blocks. -/
theorem blockSandwich_apply {ι : Type*} [Fintype ι] (ρ σ' : ι → K) (T : Matrix ι ι Blk)
    (e f : Fin h × Fin h) :
    Incidence.sandwich (blockConst K h) ρ σ' T e f =
      ∑ y, ∑ y', constantFraction (algebraMap K TF (ρ y)) * T y y' e f *
        constantFraction (algebraMap K TF (σ' y')) := by
  simp only [Incidence.sandwich, Matrix.sum_apply, blockConst, RingHom.comp_apply,
    Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]

variable {u v w K h}

/-- The inverse of `A(qZ)` is the flattened inverse of the update square. -/
theorem blockSquare_inv_apply (obs : Fin M → LowerPos n) (Q : (Matrix Ix Ix F)ˣ)
    (hQ : Q.val = qSquare K h (blkVar u v w) (blockCoeffs u v w K obs))
    (S : (Matrix (RowSquareIndex α α′ ζ) (RowSquareIndex α α′ ζ) Blk)ˣ)
    (hS : S.val = rowSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h))
    (i j : Fin (blockSize u v w)) (e f : Fin h × Fin h) :
    (Q⁻¹).val ((i, e.1), e.2) ((j, f.1), f.2) =
      (S⁻¹).val (rowIdx u v w i) (rowIdx u v w j) e f := by
  let re := rowIdx u v w
  let X : Matrix Ix Ix F :=
    (compRingEquiv _ _ _ ((S⁻¹).val.submatrix re re)).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)
  have hX : X * Q.val = 1 := by
    rw [hQ, qSquare_blockCoeffs, ← hS, submatrix_mul_equiv, ← map_mul, submatrix_mul_equiv,
      S.inv_mul, submatrix_one_equiv, map_one, submatrix_one_equiv]
  rw [Units.inv_eq_of_mul_eq_one_left hX]
  rfl

local notation "Lbl" => Label n d

/-- **Fullness.** `A(qZ)` is full exactly when the operator anchor matrix at `x_i 𝐗_i` and
`y_j 𝐘_jᵀ` is invertible. -/
theorem isUnit_blockSquare_iff (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) :
    IsUnit (qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L))) ↔
      IsUnit ((blockIncidence u v w K h).submatrix (anchorRows ζ L) id) := by
  rw [isUnit_qSquare_blockCoeffs_iff, isUnit_rowSquare_iff hz hz']
  have he : (operator α α′ ζ (extendParams (xOp u v w K h))
      (extendParams (yOp u v w K h))).submatrix (anchorObs ζ L) (allowedNumber ζ) =
      ((blockIncidence u v w K h).submatrix (anchorRows ζ L) id).submatrix
        (allowedNumber ζ).toEquiv (allowedNumber ζ).toEquiv := rfl
  rw [he]
  exact UpdSystem.isUnit_submatrix_equiv_iff _ _

/-- **The blocks of `A(qZ)⁻¹`.** `ρ_p A(qZ)⁻¹ σ_a` is the block `(P P_𝒜⁻¹)_{p,a}` of the
operator incidence matrix `P` at `x_i 𝐗_i` and `y_j 𝐘_jᵀ`, entry by entry. -/
theorem qOutput_block (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) (Q : (Matrix Ix Ix F)ˣ)
    (hQ : Q.val = qSquare K h (blkVar u v w) (blockCoeffs u v w K (anchorObs ζ L)))
    (V : (Matrix (AllowedPos ζ) (AllowedPos ζ) Blk)ˣ)
    (hV : V.val = (blockIncidence u v w K h).submatrix (anchorRows ζ L) id)
    (p : LowerPos n) (a : AllowedPos ζ) (b₁ a₁ b₂ a₂ : Fin h) :
    qOutput K h (blockRow u v w K p) (blockColumn u v w K a) (Q⁻¹).val
      (((), b₁), a₁) (((), b₂), a₂) =
      (blockIncidence u v w K h * (V⁻¹).val) p a (b₁, a₁) (b₂, a₂) := by
  unfold blockRow blockColumn
  have hSu : IsUnit (rowSquare α α′ ζ (anchorObs ζ L) (xOp u v w K h) (yOp u v w K h)) :=
    (isUnit_qSquare_blockCoeffs_iff u v w K h _).1 (hQ ▸ Q.isUnit)
  let S := hSu.unit
  have hS : S.val = rowSquare α α′ ζ (anchorObs ζ L) (xOp u v w K h) (yOp u v w K h) :=
    hSu.unit_spec
  have h61 := rowSquare_inv_anchor (blockConst K h) hz hz' L (xOp u v w K h)
    (yOp u v w K h) S hS V hV p ((allowedNumber ζ).symm a)
  rw [OrderIso.apply_symm_apply] at h61
  have hE := congrFun (congrFun h61 (b₁, a₁)) (b₂, a₂)
  change _ = (blockIncidence u v w K h * (V⁻¹).val) p a (b₁, a₁) (b₂, a₂) at hE
  rw [← hE, blockOutput_apply, blockSandwich_apply]
  let re := rowIdx u v w
  have hinv (i j : Fin (blockSize u v w)) :
      (Q⁻¹).val ((i, b₁), a₁) ((j, b₂), a₂) = (S⁻¹).val (re i) (re j) (b₁, a₁) (b₂, a₂) :=
    blockSquare_inv_apply (anchorObs ζ L) Q hQ S hS i j (b₁, a₁) (b₂, a₂)
  simp only [hinv]
  rw [← re.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← re.sum_comp]

end

end Counting.AnchorBlock
