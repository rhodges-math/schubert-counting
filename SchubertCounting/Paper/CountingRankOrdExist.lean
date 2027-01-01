module

public import SchubertCounting.Paper.CountingRankOrdTrunc
public import SchubertCounting.SkewFields.Systems

/-!
# Gaussian elimination over `D[[π]]`: existence of `orddet`

For an integral square move an entry of least order to the first position, normalize it to a
power of `π` by a unit and clear its column and row by integral operations. This file carries
out the elimination for every invertible square over `D((π))`:

* `exists_isOrdDet`: an invertible square `M` is `P diag(π^{μ_i}) Q` with `P`, `Q` units over `𝒪`,
  i.e. `orddet M` exists (and is unique by `isOrdDet_unique`);
* `IsOrdDet.submatrix`: determinant orders are invariant under a simultaneous reindexing.

The elimination is done on `Fin (n + 1)`: permutations bring an entry of least order to
`(0, 0)`, unipotent integral matrices clear the first column and row (`blk`: the block matrix
`[[a, 0], [0, B]]`), and the remaining block is treated by induction.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D]

section Reindex

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Reindexing a unit over `𝒪` by bijections gives a unit over `𝒪`. -/
theorem IsIntUnit.submatrix {P : Matrix n n (Laur D)} (hP : IsIntUnit P) (e : m ≃ n) :
    IsIntUnit (P.submatrix e e) := by
  obtain ⟨hPi, P', hP', h1, h2⟩ := hP
  refine ⟨fun i j => hPi _ _, P'.submatrix e e, fun i j => hP' _ _, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]

/-- Determinant orders are invariant under a simultaneous reindexing of rows and columns. -/
theorem IsOrdDet.submatrix {M : Matrix n n (Laur D)} {d : ℤ} (h : IsOrdDet M d) (e : m ≃ n) :
    IsOrdDet (M.submatrix e e) d := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, rfl⟩ := h
  refine ⟨P.submatrix e e, Q.submatrix e e, μ ∘ e, hP.submatrix e, hQ.submatrix e, ?_,
    Equiv.sum_comp e μ⟩
  rw [show (diagonal fun i => (piPow ((μ ∘ e) i) : Laur D)) =
      (diagonal fun i => piPow (μ i)).submatrix e e from
    (Matrix.submatrix_diagonal_equiv (fun i => (piPow (μ i) : Laur D)) e).symm,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- Reindexing an invertible matrix by bijections keeps it invertible. -/
theorem isUnit_submatrix {M : Matrix n n (Laur D)} (hM : IsUnit M) (e : m ≃ n) :
    IsUnit (M.submatrix e e) := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨⟨(u : Matrix n n (Laur D)).submatrix e e, (↑u⁻¹ : Matrix n n (Laur D)).submatrix e e,
    ?_, ?_⟩, rfl⟩
  · rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]

end Reindex

section Perm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The permutation matrix of `σ`: entry `(i, j)` is `1` if `σ i = j`. -/
def permMat (σ : Equiv.Perm n) : Matrix n n (Laur D) := fun i j => if σ i = j then 1 else 0

/-- Multiplying by a permutation matrix on the left permutes rows. -/
theorem permMat_mul (σ : Equiv.Perm n) (M : Matrix n n (Laur D)) (i j : n) :
    ((permMat σ : Matrix n n (Laur D)) * M) i j = M (σ i) j := by
  simp only [Matrix.mul_apply, permMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Multiplying by a permutation matrix on the right permutes columns. -/
theorem mul_permMat (σ : Equiv.Perm n) (M : Matrix n n (Laur D)) (i j : n) :
    (M * (permMat σ : Matrix n n (Laur D))) i j = M i (σ.symm j) := by
  simp only [Matrix.mul_apply, permMat, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro k _ hk
    rw [ite_eq_right]
    intro h
    exact hk (by rw [← h, Equiv.symm_apply_apply])
  · simp

/-- Permutation matrices are units over `𝒪`. -/
theorem isIntUnit_permMat (σ : Equiv.Perm n) : IsIntUnit (permMat (D := D) σ) := by
  have hint : ∀ τ : Equiv.Perm n, IsIntMat (permMat (D := D) τ) := fun τ i j => by
    simp only [permMat]
    split_ifs
    · exact isIntL_one
    · exact isIntL_zero
  refine ⟨hint σ, permMat σ.symm, hint _, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩ <;>
    rw [permMat_mul] <;> simp [permMat, Matrix.one_apply]

end Perm

section Block

variable {n : ℕ}

/-- The block matrix `[[a, 0], [0, B]]` of size `n + 1`. -/
def blk (a : Laur D) (B : Matrix (Fin n) (Fin n) (Laur D)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Laur D) := fun i j =>
  Fin.cases (Fin.cases a (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => B i' j') j) i

/-- The corner entry of `blk a B` is `a`. -/
@[simp] theorem blk_zero_zero (a : Laur D) (B : Matrix (Fin n) (Fin n) (Laur D)) :
    blk a B 0 0 = a := rfl

/-- The first row of `blk a B` vanishes after the corner. -/
@[simp] theorem blk_zero_succ (a : Laur D) (B : Matrix (Fin n) (Fin n) (Laur D)) (j : Fin n) :
    blk a B 0 j.succ = 0 := rfl

/-- The first column of `blk a B` vanishes below the corner. -/
@[simp] theorem blk_succ_zero (a : Laur D) (B : Matrix (Fin n) (Fin n) (Laur D)) (i : Fin n) :
    blk a B i.succ 0 = 0 := rfl

/-- The lower right block of `blk a B` is `B`. -/
@[simp] theorem blk_succ_succ (a : Laur D) (B : Matrix (Fin n) (Fin n) (Laur D)) (i j : Fin n) :
    blk a B i.succ j.succ = B i j := rfl

/-- Block diagonal matrices multiply blockwise. -/
theorem blk_mul (a a' : Laur D) (B B' : Matrix (Fin n) (Fin n) (Laur D)) :
    blk a B * blk a' B' = blk (a * a') (B * B') := by
  refine Matrix.ext fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The block identity is the identity. -/
theorem blk_one : blk (1 : Laur D) (1 : Matrix (Fin n) (Fin n) (Laur D)) = 1 := by
  refine Matrix.ext fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- A block of a power of `π` and a diagonal of powers is diagonal. -/
theorem blk_diag (o : ℤ) (μ : Fin n → ℤ) :
    blk (piPow o : Laur D) (diagonal fun i => piPow (μ i)) =
      diagonal fun i => piPow ((Fin.cons o μ : Fin (n + 1) → ℤ) i) := by
  refine Matrix.ext fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- A block sum of units over `𝒪` is a unit over `𝒪`. -/
theorem isIntUnit_blk {u u' : Laur D} (hu : IsIntL u) (hu' : IsIntL u') (h1 : u * u' = 1)
    (h2 : u' * u = 1) {P : Matrix (Fin n) (Fin n) (Laur D)} (hP : IsIntUnit P) :
    IsIntUnit (blk u P) := by
  obtain ⟨hPi, P', hP', e1, e2⟩ := hP
  have hint : ∀ {a : Laur D} {B : Matrix (Fin n) (Fin n) (Laur D)}, IsIntL a → IsIntMat B →
      IsIntMat (blk a B) := fun ha hB i j => by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact ha
    · exact isIntL_zero
    · exact isIntL_zero
    · exact hB i j
  exact ⟨hint hu hPi, blk u' P', hint hu' hP', by rw [blk_mul, h1, e1, blk_one],
    by rw [blk_mul, h2, e2, blk_one]⟩

end Block

end Counting
