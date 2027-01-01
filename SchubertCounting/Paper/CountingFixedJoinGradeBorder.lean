module

public import SchubertCounting.Paper.CountingFixedJoinGrade
public import SchubertCounting.Paper.CountingRankDigitSecond

/-! # Degree and scaling of ordinary split determinant polynomials -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix MvPolynomial Finset HahnSeries

section Degree

variable {R σ m n : Type*} [CommRing R]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- With a zero lower-right block, a nonzero determinant term has one constant
border entry in each lower row and lower column. Its degree is bounded by the number
of remaining entries from the square. -/
theorem totalDegree_det_affine_border
    (A : Matrix m m (MvPolynomial σ R)) (B : Matrix m n R) (U : Matrix n m R)
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) :
    (fromBlocks A (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0).det.totalDegree ≤
      Fintype.card m - Fintype.card n := by
  let M := fromBlocks A (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0
  let left : m ⊕ n → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  change M.det.totalDegree ≤ _
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  by_cases hn : ∃ j i : n, τ (Sum.inr j) = Sum.inr i
  · obtain ⟨j, i, h⟩ := hn
    have hZero : M (τ (Sum.inr j)) (Sum.inr j) = 0 := by simp [M, h]
    have hProd : (∏ t : m ⊕ n, M (τ t) t) = 0 :=
      Finset.prod_eq_zero (f := fun t => M (τ t) t) (Finset.mem_univ (Sum.inr j)) hZero
    rw [hProd, totalDegree_zero]
    exact Nat.zero_le _
  · have hAll (j : n) : left (τ (Sum.inr j)) = 1 := by
      cases hj : τ (Sum.inr j) with
      | inl i => rfl
      | inr i => exact (hn ⟨j, i, hj⟩).elim
    have hSum := Equiv.sum_comp τ left
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hSum
    have hR : (∑ j : n, left (τ (Sum.inr j))) = Fintype.card n := by simp [hAll]
    rw [hR] at hSum
    have hCount : (∑ j : m, left (τ (Sum.inl j))) = Fintype.card m - Fintype.card n := by
      have hC : (∑ j : m, left (τ (Sum.inl j))) + Fintype.card n = Fintype.card m := by
        simpa [left] using hSum
      omega
    let weight : m ⊕ n → ℕ := Sum.elim (fun j => left (τ (Sum.inl j))) (fun _ => 0)
    refine (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum (f := fun j => (M (τ j) j).totalDegree)
      (g := weight) fun j _ => ?_).trans ?_)
    · rcases j with j | j
      · cases h : τ (Sum.inl j) with
        | inl i => simpa [M, weight, left, h] using hA i j
        | inr i => simp [M, weight, left, h]
      · cases h : τ (Sum.inr j) <;> simp [M, weight]
    · rw [Fintype.sum_sum_type]
      simpa [weight] using hCount.le

end Degree

section Scaling

variable {k σ m n : Type*} [Field k]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

local notation "R" => LaurentSeries k
local notation "P" => MvPolynomial σ R
local notation:max "H[" e "]" => (MvPolynomial.C (HahnSeries.single e (1 : k)) : P)

/-- The variable scaling fixes Laurent constants in the polynomial ring. -/
@[simp] theorem gradeScale_C (w : σ → ℤ) (c : R) :
    gradeScale w (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [gradeScale, eval₂Hom_C]

/-- The variable scaling acts on a variable by its designated Laurent monomial. -/
@[simp] theorem gradeScale_X (w : σ → ℤ) (i : σ) :
    (gradeScale w (MvPolynomial.X i : P)) = H[w i] * MvPolynomial.X i := by
  rw [gradeScale, eval₂Hom_X']

private theorem laurMon_mulpow (a b : ℤ) (p q : ℕ) :
    H[a] ^ p * H[b] ^ q = H[(a * p) + (b * q)] := by
  rw [← map_pow (MvPolynomial.C : R →+* P), ← map_pow (MvPolynomial.C : R →+* P),
    ← map_mul (MvPolynomial.C : R →+* P), HahnSeries.single_pow, HahnSeries.single_pow,
    HahnSeries.single_mul_single]
  simp [mul_comm]

/-- Factoring out the scaled constant from every row of a square gives the affine
grade transformation with degree equal to the size of the square. -/
theorem det_affine_grade (A : Matrix m m P) (b : Bool) (w : σ → Bool) :
    (H[(b.toNat : ℤ)] •
      (gradeScale (fun i => (w i).toNat - (b.toNat : ℤ))).mapMatrix A).det =
        affineGradeScale (Fintype.card m) b w A.det := by
  rw [Matrix.det_smul, ← RingHom.map_det, affineGradeScale, ← map_pow, HahnSeries.single_pow]
  simp [mul_comm]

private theorem map_affine_border (w : σ → ℤ) (A : Matrix m m P)
    (B : Matrix m n R) (U : Matrix n m R) :
    (gradeScale w).mapMatrix (fromBlocks A (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0) =
      fromBlocks ((gradeScale w).mapMatrix A) (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0 := by
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The border has the same grade transformation with the degree reduced by its border
size. Scaling the square rows and oppositely scaling the border columns leaves both
constant end maps unchanged. -/
theorem det_affine_border_grade (A : Matrix m m P) (B : Matrix m n R) (U : Matrix n m R)
    (b : Bool) (w : σ → Bool) (hm : Fintype.card n ≤ Fintype.card m) :
    (fromBlocks (H[(b.toNat : ℤ)] •
      ((gradeScale (fun i => (w i).toNat - (b.toNat : ℤ))).mapMatrix A))
      (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0).det =
        affineGradeScale (Fintype.card m - Fintype.card n) b w
          (fromBlocks A (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0).det := by
  let a : ℤ := b.toNat
  let g := gradeScale (k := k) (fun i => (w i).toNat - (b.toNat : ℤ))
  let L : Matrix (m ⊕ n) (m ⊕ n) P := diagonal (Sum.elim (fun _ : m => H[a]) (fun _ : n => 1))
  let Q : Matrix (m ⊕ n) (m ⊕ n) P := diagonal (Sum.elim (fun _ : m => 1) (fun _ : n => H[-a]))
  let M : Matrix (m ⊕ n) (m ⊕ n) P := fromBlocks A (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0
  have ha : H[a] * H[-a] = 1 := by
    rw [← map_mul, HahnSeries.single_mul_single, add_neg_cancel, one_mul,
      HahnSeries.single_zero_one, map_one]
  have hM : fromBlocks (H[a] • g.mapMatrix A) (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0 =
      L * g.mapMatrix M * Q := by
    have hg : g.mapMatrix M =
        fromBlocks (g.mapMatrix A) (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0 :=
      map_affine_border _ A B U
    rw [hg]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    · simp [L, Q, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
    · simp only [L, Q, Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inl, Sum.elim_inr,
        fromBlocks_apply₁₂, Matrix.map_apply]
      rw [mul_comm H[a], mul_assoc, ha, mul_one]
    · simp [L, Q, Matrix.diagonal_mul, Matrix.mul_diagonal]
    · simp [L, Q, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hL : L.det = H[a] ^ Fintype.card m := by
    unfold L
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]
    simp
  have hQ : Q.det = H[-a] ^ Fintype.card n := by
    unfold Q
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]
    simp
  have hExp : a * (Fintype.card m : ℤ) + -a * (Fintype.card n : ℤ) =
      a * (↑(Fintype.card m - Fintype.card n) : ℤ) := by
    rw [Int.ofNat_sub hm]
    ring
  change (fromBlocks (H[a] • g.mapMatrix A) (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0).det =
    H[a * (↑(Fintype.card m - Fintype.card n) : ℤ)] * g M.det
  rw [hM, Matrix.det_mul, Matrix.det_mul, hL, hQ, ← RingHom.map_det, mul_right_comm,
    laurMon_mulpow, hExp]

end Scaling

end Counting.FixedJoin
