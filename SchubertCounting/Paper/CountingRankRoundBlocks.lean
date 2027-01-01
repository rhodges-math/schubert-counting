module

public import SchubertCounting.Paper.CountingRankSecondMove
public import SchubertCounting.Paper.CountingRankSecondBound
public import SchubertCounting.Paper.CountingRankEvalDomainFactor
public import SchubertCounting.Paper.CountingLatticeFlat

/-!
# Whole blocks (rounding the rank)

If each `Y_i` belongs to this ring, elimination on the `r` by `r` matrix of blocks gives rank a
multiple of `h` over `𝔻_L(z)`. Indeed, each invertible row or column operation on blocks is
invertible over `𝔻_L(z)`, and a pivot block contributes rank `h`. The rank is attained on a
square of whole blocks.

For a division ring `S` of `h × h` matrices over a division ring `F` and a matrix `M` of blocks
from `S`:

* `exists_cols_isUnit`, `exists_rows_isUnit`: a matrix with a right (left) inverse has an
  invertible square on as many columns (rows);
* `exists_block_square`: the flattened `M` has rank at most `ρ h`, where `ρ` is the rank of `M`
  over `S`, and an invertible square on `ρ` whole block rows and `ρ` whole block columns.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Square

variable {R : Type*} [DivisionRing R] {n ρ : ℕ}

/-- A matrix with a right inverse has rank equal to its number of rows. -/
theorem rightRank_of_rightInv (B : Matrix (Fin ρ) (Fin n) R) (Q : Matrix (Fin n) (Fin ρ) R)
    (hQ : B * Q = 1) : rightRank B = ρ := by
  have htop : LinearMap.range (mulVecRight B) = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ⟨Q *ᵥ v, ?_⟩
    rw [mulVecRight_apply, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  unfold rightRank
  rw [htop, finrank_top, finrank_columns, Fintype.card_fin]

/-- **A matrix with a right inverse has an invertible square on as many columns.** -/
theorem exists_cols_isUnit (B : Matrix (Fin ρ) (Fin n) R) (Q : Matrix (Fin n) (Fin ρ) R)
    (hQ : B * Q = 1) : ∃ J : Fin ρ → Fin n, IsUnit (B.submatrix id J) := by
  obtain ⟨J, -, hJ⟩ := exists_cols B (rightRank_of_rightInv B Q hQ).ge
  exact ⟨J, (isUnit_iff_mulVec_eq_zero _).mpr hJ⟩

/-- The transpose over the opposite ring. -/
def opTr {m n' : Type*} (A : Matrix m n' R) : Matrix n' m Rᵐᵒᵖ :=
  fun j i => MulOpposite.op (A i j)

/-- The opposite transpose reverses products. -/
theorem opTr_mul {m n' l : Type*} [Fintype n'] (A : Matrix m n' R) (B : Matrix n' l R) :
    opTr (A * B) = opTr B * opTr A := by
  ext i j
  simp only [opTr, Matrix.mul_apply, Finset.op_sum, MulOpposite.op_mul]

/-- **A matrix with a left inverse has an invertible square on as many rows.** -/
theorem exists_rows_isUnit (A : Matrix (Fin n) (Fin ρ) R) (P : Matrix (Fin ρ) (Fin n) R)
    (hP : P * A = 1) : ∃ J : Fin ρ → Fin n, IsUnit (A.submatrix J id) := by
  have h1 : opTr A * opTr P = 1 := by
    rw [← opTr_mul, hP]
    ext i j
    by_cases h : i = j <;> simp [opTr, Matrix.one_apply, h, eq_comm]
  obtain ⟨J, hJ⟩ := exists_cols_isUnit (opTr A) (opTr P) h1
  refine ⟨J, (isUnit_iff_mulVec_eq_zero _).mpr fun v hv => ?_⟩
  obtain ⟨u, hu⟩ := hJ
  let W : Matrix (Fin ρ) (Fin ρ) R :=
    Matrix.of fun a b => MulOpposite.unop ((↑u⁻¹ : Matrix (Fin ρ) (Fin ρ) Rᵐᵒᵖ) b a)
  have hW : W * A.submatrix J id = 1 := by
    have h2 := u.mul_inv
    rw [hu] at h2
    ext a c
    have := congrFun (congrFun h2 c) a
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, opTr, id, Matrix.one_apply] at this
    simp only [Matrix.mul_apply, W, Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
    have h3 := congrArg MulOpposite.unop this
    simp only [Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_op] at h3
    refine h3.trans ?_
    by_cases h : c = a
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← Matrix.one_mulVec v, ← hW, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

end Square

section Blocks

variable {F : Type*} [DivisionRing F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Type*} [DivisionRing A] (f : A →+* Matrix ι ι F) {n : ℕ}

/-- Flattening preserves invertibility. -/
theorem isUnit_flatMat_map {d : Type*} [Fintype d] [DecidableEq d] {U : Matrix d d A}
    (hU : IsUnit U) : IsUnit (flatMat (U.map f)) := by
  obtain ⟨u, rfl⟩ := hU
  have h1 : ∀ X Y : Matrix d d A, X * Y = 1 → flatMat (X.map f) * flatMat (Y.map f) = 1 :=
    fun X Y h => by
      rw [← flatMatBlk_mul, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f),
        flatMatBlk_one]
  exact ⟨⟨_, _, h1 _ _ u.mul_inv, h1 _ _ u.inv_mul⟩, rfl⟩

/-- **The rank of a matrix of blocks is attained on whole blocks.** -/
theorem exists_block_square (M : Matrix (Fin n) (Fin n) A) :
    ∃ (ρ : ℕ) (R Sc : Fin ρ → Fin n),
      rightRank (flatMat (M.map f)) ≤ ρ * Fintype.card ι ∧
        IsUnit ((flatMat (M.map f)).submatrix (Prod.map R id) (Prod.map Sc id)) := by
  classical
  obtain ⟨A', B, P, Q, hM, hP, hQ⟩ := exists_rank_factor M
  obtain ⟨R, hR⟩ := exists_rows_isUnit A' P hP
  obtain ⟨Sc, hS⟩ := exists_cols_isUnit B Q hQ
  refine ⟨rightRank M, R, Sc, ?_, ?_⟩
  · rw [show flatMat (M.map f) = flatMat (A'.map f) * flatMat (B.map f) by
      rw [← flatMatBlk_mul, ← Matrix.map_mul, ← hM]]
    refine (rightRank_mul_le _ _).trans ((rightRank_le_card _).trans ?_)
    simp [Fintype.card_prod]
  · have hsq : (flatMat (M.map f)).submatrix (Prod.map R id) (Prod.map Sc id) =
        flatMat ((A'.submatrix R id * B.submatrix id Sc).map f) := by
      ext ⟨a, i⟩ ⟨c, j⟩
      simp only [Matrix.submatrix_apply, flatMat, Matrix.map_apply, Prod.map_apply, id]
      rw [congrFun (congrFun hM (R a)) (Sc c)]
      rfl
    rw [hsq]
    exact isUnit_flatMat_map f (hR.mul hS)

end Blocks

end Counting
