module

public import SchubertCounting.Paper.CountingAnchorPencilColSquare
public import SchubertCounting.Paper.CountingVectorValuationCorollary
public import SchubertCounting.Paper.CountingGaussTransferCyclicGeometry

/-!
# The pencil of Lemma 6.10 at the operators `(q, t)Z`

Adjoin to the left multipliers `𝐗_1, …, 𝐗_g` one generic matrix `𝖱_a` for each anchor, so that
the first list has length `ℓ(v) + M` and the second list is `𝐘_1, …, 𝐘_r`. Index the operators
by the variables `(q, t)`: `𝐗_i` by `x_i`, `𝖱_a` by `t_a` and `𝐘_j` by `y_j`. The letters
`(q, t)Z` of Corollary 6.13 are then `x_i 𝐗_i`, `t_a 𝖱_a` and `y_j 𝐘_jᵀ`, and the pencil `A` of
Lemma 6.10, written with the indices `0, …, s - 1`, gives `A((q, t)Z)`.

* `colVar`: the variable indexing each operator.
* `colCoeffs`: the coefficient matrices of the pencil `A`.
* `colIncidence`: the operator incidence matrix `𝐌` at `x_i 𝐗_i` and `y_j 𝐘_jᵀ`.
* `qPencil_colCoeffs`: the pencil at the operators is the square of Lemma 6.10 at `x_i 𝐗_i`,
  `y_j 𝐘_jᵀ` and `t_a 𝖱_a`.
* `isUnit_qSquare_colCoeffs_iff`: the pencil is full exactly when its square is invertible.
* `qSquare_inv_apply`: the inverse of `A((q, t)Z)` is the flattened inverse of the square.
-/

@[expose] public section

namespace Counting.AnchorColumn

open CentralMultivar GaussSeries Incidence Matrix SkewFields VectorValuation OrderPrice
  BruhatIntervals.TypeA

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Idx" => ChartAnchorVar u v w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "Sch" => schedule α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)

/-- **The variable of each operator**: `x_i` for `𝐗_i`, `t_a` for `𝖱_a` and `y_j` for `𝐘_j`. -/
def colVar : Fin (g + M) ⊕ Fin r → Idx
  | .inl i => Fin.addCases (motive := fun _ => Idx) (fun i => .inl i)
      (fun a => .inr (.inr (allowedNumber ζ a))) i
  | .inr j => .inr (.inl j)

/-- The size `s` of the pencil: the update unknowns, the initial unknowns and `D`. -/
abbrev colSize : ℕ := (Sch).length + M + 1

/-- The indices of the update square: the update unknowns, then the initial unknowns. -/
def rowIdx : Fin ((Sch).length + M) ≃ RowSquareIndex α α′ ζ :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumEmpty _ _).symm)

/-- The indices `0, …, s - 1` of the pencil: the update unknowns, the initial unknowns, then
`D`. -/
def colEquiv : Fin (colSize u v w) ≃ ColSquareIndex α α′ ζ :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (rowIdx u v w) finOneEquiv)

/-- The first `s - 1` indices of the pencil of Lemma 6.10 are those of the update square. -/
theorem colEquiv_castSucc (x : Fin ((Sch).length + M)) :
    colEquiv u v w (Fin.castSucc x) = .inl (rowIdx u v w x) := by
  simp [colEquiv, finSumFinEquiv_symm_apply_castSucc]

/-- The last index of the pencil of Lemma 6.10 is the unknown `D`. -/
theorem colEquiv_last : colEquiv u v w (Fin.last _) = .inr () := by
  simp [colEquiv]

/-- **The affine pencil `A` of Lemma 6.10**, with the indices `0, …, s - 1`. -/
def colCoeffs (K : Type) [Field K] (obs : Fin M → LowerPos n)
    (l : Option (Fin (g + M) ⊕ Fin r)) : Matrix (Fin (colSize u v w)) (Fin (colSize u v w)) K :=
  (colSquarePencil α α′ ζ obs l).submatrix (colEquiv u v w) (colEquiv u v w)

variable (K : Type) [Field K] (h : ℕ)

local notation "TF" => TensorGenField K (Fin (g + M)) (Fin r) h h
local notation "Blk" => Matrix (Fin h × Fin h) (Fin h × Fin h) (Frac TF Idx)
local notation "Ix" => ((Fin (colSize u v w) × Fin h) × Fin h)

/-- The operators `x_i 𝐗_i` of the first chart. -/
def xOp (i : Fin g) : Blk := qLetter K h (colVar u v w) (.inl (Fin.castAdd M i))

/-- The operators `t_a 𝖱_a` of the anchor equations. -/
def tOp (a : Fin M) : Blk := qLetter K h (colVar u v w) (.inl (Fin.natAdd g a))

/-- The operators `y_j 𝐘_jᵀ` of the second chart. -/
def yOp (j : Fin r) : Blk := qLetter K h (colVar u v w) (.inr j)

/-- **The operator incidence matrix `𝐌`** at the operators `x_i 𝐗_i` and `y_j 𝐘_jᵀ`. -/
def colIncidence : Matrix (LowerPos n) (AllowedPos ζ) Blk :=
  operator α α′ ζ (extendParams (xOp u v w K h)) (extendParams (yOp u v w K h))

/-- The letters of the pencil of Lemma 6.10 are `x_i 𝐗_i`, `t_a 𝖱_a` and `y_j 𝐘_j`. -/
theorem qLetter_colVar :
    qLetter K h (colVar u v w) =
      Sum.elim (Fin.append (xOp u v w K h) (tOp u v w K h)) (yOp u v w K h) := by
  funext l
  rcases l with i | j
  · refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Sum.elim_inl, Fin.append_left]
      rfl
    · rw [Sum.elim_inl, Fin.append_right]
      rfl
  · rfl

/-- The pencil at the operators is the square of Lemma 6.10 at `x_i 𝐗_i`, `y_j 𝐘_jᵀ` and
`t_a 𝖱_a`. -/
theorem qPencil_colCoeffs (obs : Fin M → LowerPos n) :
    qPencil K h (colVar u v w) (colCoeffs u v w K obs) =
      (colSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h) (tOp u v w K h)).submatrix
        (colEquiv u v w) (colEquiv u v w) := by
  rw [← eval_colSquarePencil_ring α α′ ζ (blockConst K h) obs, ← qLetter_colVar]
  rfl

/-- `A((q, t)Z)` as an ordinary matrix is the flattened square. -/
theorem qSquare_colCoeffs (obs : Fin M → LowerPos n) :
    qSquare K h (colVar u v w) (colCoeffs u v w K obs) =
      (compRingEquiv _ _ _ ((colSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h)
        (tOp u v w K h)).submatrix (colEquiv u v w) (colEquiv u v w))).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  rw [qSquare, qPencil_colCoeffs]
  rfl

/-- The pencil of Lemma 6.10 is full iff its square is invertible. -/
theorem isUnit_qSquare_colCoeffs_iff (obs : Fin M → LowerPos n) :
    IsUnit (qSquare K h (colVar u v w) (colCoeffs u v w K obs)) ↔
      IsUnit (colSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h) (tOp u v w K h)) := by
  rw [qSquare_colCoeffs, UpdSystem.isUnit_submatrix_equiv_iff,
    _root_.isUnit_map_iff (compRingEquiv _ _ (Frac TF Idx)),
    UpdSystem.isUnit_submatrix_equiv_iff]

/-- Entries of `u P v`, for a matrix `P` of blocks written as an ordinary matrix. -/
theorem qOutput_apply {s : ℕ} (u' v' : Fin s → K)
    (P : Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Frac TF Idx))
    (b₁ a₁ b₂ a₂ : Fin h) :
    qOutput K h u' v' P (((), b₁), a₁) (((), b₂), a₂) =
      ∑ i, ∑ j, constantFraction (algebraMap K TF (u' i)) * P ((i, b₁), a₁) ((j, b₂), a₂) *
        constantFraction (algebraMap K TF (v' j)) := by
  simp only [qOutput, Matrix.mul_apply, rankKronR, replicateRow_apply, replicateCol_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.comp_apply, RingHom.comp_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- Entries of a scalar sandwich of blocks. -/
theorem sandwich_blockConst_apply {ι : Type*} [Fintype ι] (ρ σ' : ι → K) (T : Matrix ι ι Blk)
    (e f : Fin h × Fin h) :
    Incidence.sandwich (blockConst K h) ρ σ' T e f =
      ∑ y, ∑ y', constantFraction (algebraMap K TF (ρ y)) * T y y' e f *
        constantFraction (algebraMap K TF (σ' y')) := by
  simp only [Incidence.sandwich, Matrix.sum_apply, blockConst, RingHom.comp_apply,
    Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]

variable {u v w K h}

/-- The inverse of `A((q, t)Z)` is the flattened inverse of the square. -/
theorem qSquare_inv_apply (obs : Fin M → LowerPos n) (Q : (Matrix Ix Ix (Frac TF Idx))ˣ)
    (hQ : Q.val = qSquare K h (colVar u v w) (colCoeffs u v w K obs))
    (S : (Matrix (ColSquareIndex α α′ ζ) (ColSquareIndex α α′ ζ) Blk)ˣ)
    (hS : S.val = colSquare α α′ ζ obs (xOp u v w K h) (yOp u v w K h) (tOp u v w K h))
    (i j : Fin (colSize u v w)) (e f : Fin h × Fin h) :
    (Q⁻¹).val ((i, e.1), e.2) ((j, f.1), f.2) =
      (S⁻¹).val (colEquiv u v w i) (colEquiv u v w j) e f := by
  let re := colEquiv u v w
  let X : Matrix Ix Ix (Frac TF Idx) :=
    (compRingEquiv _ _ _ ((S⁻¹).val.submatrix re re)).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)
  have hX : X * Q.val = 1 := by
    rw [hQ, qSquare_colCoeffs, ← hS, submatrix_mul_equiv, ← map_mul, submatrix_mul_equiv,
      S.inv_mul, submatrix_one_equiv, map_one, submatrix_one_equiv]
  rw [Units.inv_eq_of_mul_eq_one_left hX]
  rfl

local notation "Lbl" => Label n (numParams α α′ ζ)

end

end Counting.AnchorColumn
