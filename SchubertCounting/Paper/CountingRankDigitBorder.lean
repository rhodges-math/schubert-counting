module

public import SchubertCounting.Paper.CountingRankOptExist
public import SchubertCounting.Paper.CountingRankOrdProd

/-!
# Determinant orders of bordered squares (for the weight-change bounds)

The evaluated determinant of the border divided by that of the defining square is, up to sign,
the determinant of the evaluated output. Over `D((π))`: for an invertible square `Q` with
`orddet Q = d` and a nonzero scalar output `x = C Q⁻¹ B`, the bordered square
`[[Q, B], [C, 0]]` has `orddet = d + ord x` (`isOrdDet_border`). The proof factors the border
as a lower unitriangular block matrix, `diag(Q, -x)` and an upper unitriangular block matrix;
unitriangular block matrices have determinant order zero (`isOrdDet_upper`, `isOrdDet_lower`:
elementary triangular additions have order zero for this rule, since diagonal conjugation can
make such a matrix and its inverse integral).
-/

@[expose] public section

namespace Counting

namespace CostChange

open Matrix SkewFields

variable {D : Type*} [DivisionRing D]

/-- `orddet diag(π^{μ_i}) = ∑ μ_i`. -/
theorem isOrdDet_diagonal {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℤ) :
    IsOrdDet (diagonal fun i => (piPow (μ i) : Laur D)) (∑ i, μ i) :=
  ⟨1, 1, μ, isIntUnit_one, isIntUnit_one, by rw [Matrix.one_mul, Matrix.mul_one], rfl⟩

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Block diagonal units over `𝒪`. -/
theorem isIntUnit_fromBlocks {P : Matrix m m (Laur D)} {P' : Matrix n n (Laur D)}
    (hP : IsIntUnit P) (hP' : IsIntUnit P') : IsIntUnit (fromBlocks P 0 0 P') := by
  obtain ⟨hPi, Q, hQ, h1, h2⟩ := hP
  obtain ⟨hPi', Q', hQ', h1', h2'⟩ := hP'
  refine ⟨?_, fromBlocks Q 0 0 Q', ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact hPi i j
    · exact isIntL_zero
    · exact isIntL_zero
    · exact hPi' i j
  · rintro (i | i) (j | j)
    · exact hQ i j
    · exact isIntL_zero
    · exact isIntL_zero
    · exact hQ' i j
  · rw [fromBlocks_multiply]; simp [h1, h1']
  · rw [fromBlocks_multiply]; simp [h2, h2']

/-- `orddet` is additive on block diagonal squares. -/
theorem IsOrdDet.fromBlocks_diag {A : Matrix m m (Laur D)} {B : Matrix n n (Laur D)} {a b : ℤ}
    (hA : IsOrdDet A a) (hB : IsOrdDet B b) : IsOrdDet (fromBlocks A 0 0 B) (a + b) := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, rfl⟩ := hA
  obtain ⟨P', Q', ν, hP', hQ', rfl, rfl⟩ := hB
  refine ⟨fromBlocks P 0 0 P', fromBlocks Q 0 0 Q', Sum.elim μ ν, isIntUnit_fromBlocks hP hP',
    isIntUnit_fromBlocks hQ hQ', ?_, by rw [Fintype.sum_sum_type]; rfl⟩
  have hd : (diagonal fun i => (piPow (Sum.elim μ ν i) : Laur D)) =
      fromBlocks (diagonal fun i => piPow (μ i)) 0 0 (diagonal fun i => piPow (ν i)) := by
    rw [fromBlocks_diagonal]
    congr 1
    funext i
    rcases i with i | i <;> rfl
  rw [hd, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- The `1 × 1` matrix with entry `y`. -/
def scalarMat (y : Laur D) : Matrix (Fin 1) (Fin 1) (Laur D) := Matrix.of fun _ _ => y

/-- `orddet [y] = ord y` for `y ≠ 0`. -/
theorem isOrdDet_scalarMat {y : Laur D} (hy : y ≠ 0) : IsOrdDet (scalarMat y) (ordZ y) := by
  obtain ⟨u, hu, hr, hyu⟩ := eq_piPow_mul_unit hy
  have hu0 : u ≠ 0 := fun h => hr (by rw [h]; rfl)
  obtain ⟨hui, -⟩ := isIntL_inv hu hr
  refine ⟨1, scalarMat u, fun _ => ordZ y, isIntUnit_one,
    ⟨fun _ _ => hu, scalarMat u⁻¹, fun _ _ => hui, ?_, ?_⟩, ?_, by simp⟩
  · refine Matrix.ext fun i j => ?_
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [scalarMat, Matrix.mul_apply, mul_inv_cancel₀ hu0]
  · refine Matrix.ext fun i j => ?_
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [scalarMat, Matrix.mul_apply, inv_mul_cancel₀ hu0]
  · refine Matrix.ext fun i j => ?_
    simp only [scalarMat, Matrix.one_mul, Matrix.diagonal_mul, Matrix.of_apply]
    exact hyu

/-- `ord (-x) = ord x`. -/
theorem ordZ_neg (x : Laur D) : ordZ (-x) = ordZ x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · exact ordZ_eq (fun j hj => by rw [coeffL_neg, coeffL_lt_ordZ hj, neg_zero])
      (by rw [coeffL_neg, neg_ne_zero]; exact coeffL_ordZ hx)

/-- Conjugation by a diagonal power of `π`. -/
theorem isOrdDet_conj_diag {N : Matrix (m ⊕ n) (m ⊕ n) (Laur D)} (e : m ⊕ n → ℤ)
    (hN : IsIntUnit (diagonal (fun p => piPow (e p)) * N * diagonal fun p => piPow (-e p))) :
    IsOrdDet N 0 := by
  have h1 := isOrdDet_diagonal (D := D) (fun p => -e p)
  have h2 := isOrdDet_diagonal (D := D) e
  have := (h1.mul hN.isOrdDet).mul h2
  rw [Finset.sum_neg_distrib, neg_add_cancel_comm] at this
  convert this using 1
  simp only [← Matrix.mul_assoc, diagonal_mul_diagonal]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal]
  simp only [piPow_mul, neg_add_cancel, piPow_zero, diagonal_one,
    Matrix.one_mul, Matrix.mul_one]

/-- **Upper unitriangular block matrices have determinant order zero.** -/
theorem isOrdDet_upper (N : Matrix m n (Laur D)) : IsOrdDet (fromBlocks 1 N 0 1) 0 := by
  obtain ⟨c, hc⟩ := exists_int_scale_mat N
  let N' : Matrix m n (Laur D) := fun i l => piPow c * N i l
  refine isOrdDet_conj_diag (Sum.elim (fun _ => c) fun _ => 0)
    ⟨?_, fromBlocks 1 (Matrix.of fun i l => -(piPow c * N i l)) 0 1, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₁₁, Sum.elim_inl, Matrix.one_apply]
      split_ifs
      · rw [mul_one, piPow_mul, add_neg_cancel]; exact isIntL_one
      · rw [mul_zero, zero_mul]; exact isIntL_zero
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
        neg_zero, piPow_zero, mul_one]
      exact hc i j
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
        zero_mul]
      exact isIntL_zero
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₂₂, Sum.elim_inr, neg_zero,
        piPow_zero, one_mul, mul_one]
      exact isIntMat_one i j
  · rintro (i | i) (j | j)
    · exact isIntMat_one i j
    · exact isIntL_neg (hc i j)
    · exact isIntL_zero
    · exact isIntMat_one i j
  · refine Matrix.ext fun p p' => ?_
    rcases p with i | i <;> rcases p' with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, Matrix.one_apply, piPow_mul,
        piPow_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.of_apply]
  · refine Matrix.ext fun p p' => ?_
    rcases p with i | i <;> rcases p' with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, Matrix.one_apply, piPow_mul,
        piPow_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.of_apply]

/-- **Lower unitriangular block matrices have determinant order zero.** -/
theorem isOrdDet_lower (N : Matrix n m (Laur D)) : IsOrdDet (fromBlocks 1 0 N 1) 0 := by
  obtain ⟨c, hc⟩ := exists_int_scale_mat N
  let N' : Matrix n m (Laur D) := fun i l => piPow c * N i l
  refine isOrdDet_conj_diag (Sum.elim (fun _ => 0) fun _ => c)
    ⟨?_, fromBlocks 1 0 (Matrix.of fun i l => -(piPow c * N i l)) 1, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₁₁, Sum.elim_inl, neg_zero,
        piPow_zero, one_mul, mul_one]
      exact isIntMat_one i j
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero,
        zero_mul]
      exact isIntL_zero
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr,
        neg_zero, piPow_zero, mul_one]
      exact hc i j
    · simp only [diagonal_mul, mul_diagonal, fromBlocks_apply₂₂, Sum.elim_inr, Matrix.one_apply]
      split_ifs
      · rw [mul_one, piPow_mul, add_neg_cancel]; exact isIntL_one
      · rw [mul_zero, zero_mul]; exact isIntL_zero
  · rintro (i | i) (j | j)
    · exact isIntMat_one i j
    · exact isIntL_zero
    · exact isIntL_neg (hc i j)
    · exact isIntMat_one i j
  · refine Matrix.ext fun p p' => ?_
    rcases p with i | i <;> rcases p' with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, Matrix.one_apply, piPow_mul,
        piPow_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.of_apply]
  · refine Matrix.ext fun p p' => ?_
    rcases p with i | i <;> rcases p' with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, Matrix.one_apply, piPow_mul,
        piPow_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.of_apply]

/-- **The determinant order of a bordered square**: for `Q` invertible with `orddet Q = d` and a
nonzero output `x = C Q⁻¹ B`, `orddet [[Q, B], [C, 0]] = d + ord x`. -/
theorem isOrdDet_border {Q Qi : Matrix n n (Laur D)} (h1 : Q * Qi = 1) (h2 : Qi * Q = 1)
    (B : Matrix n (Fin 1) (Laur D)) (C : Matrix (Fin 1) n (Laur D)) {d : ℤ} (hQ : IsOrdDet Q d)
    (hx : (C * Qi * B) 0 0 ≠ 0) :
    IsOrdDet (fromBlocks Q B C 0) (d + ordZ ((C * Qi * B) 0 0)) := by
  have hX : IsOrdDet (-(C * Qi * B)) (ordZ ((C * Qi * B) 0 0)) := by
    have : -(C * Qi * B) = scalarMat (-(C * Qi * B) 0 0) := by
      ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      rfl
    rw [this, ← ordZ_neg]
    exact isOrdDet_scalarMat (neg_ne_zero.mpr hx)
  have := ((isOrdDet_lower (C * Qi)).mul (IsOrdDet.fromBlocks_diag hQ hX)).mul
    (isOrdDet_upper (Qi * B))
  rw [zero_add, add_zero] at this
  convert this using 1
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_neg]
  rw [Matrix.mul_assoc C Qi Q, h2, Matrix.mul_one, ← Matrix.mul_assoc Q Qi B, h1,
    Matrix.one_mul]
  congr 1 <;> simp [Matrix.mul_assoc]

end CostChange

end Counting
