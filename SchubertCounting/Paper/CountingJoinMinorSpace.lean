module

public import SchubertCounting.Paper.CountingCoeffPathWordSelectSpec
public import SchubertCounting.Paper.CountingDetOrder
public import SchubertCounting.Paper.CountingRankLeadingTest
public import SchubertCounting.Paper.CountingRankSecondSub

/-! # Coordinates from a full-rank minor -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields Module

section Minor

variable {D : Type*} [DivisionRing D] {m n : ℕ}

/-- There is a minimum-order full minor of size equal to the right rank. -/
theorem exists_min_rank_minor (Q : Matrix (Fin m) (Fin n) (Laur D)) :
    let r := rightRank Q
    ∃ (I : Fin r → Fin m) (J : Fin r → Fin n) (A : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      A.val = Q.submatrix I J ∧
        ∀ (I' : Fin r → Fin m) (J' : Fin r → Fin n),
          detOrder A.val ≤ detOrder (Q.submatrix I' J') := by
  classical
  dsimp only
  let r := rightRank Q
  let IJ := (Fin r → Fin m) × (Fin r → Fin n)
  let f : IJ → WithTop ℤ := fun p => detOrder (Q.submatrix p.1 p.2)
  let p₀ : IJ := (OptFP.normalizeBasisRows Q, OptFP.colBasisIdx Q)
  have hp₀ : f p₀ < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    exact fun h => (detOrder_eq_top_iff.mp h) (coeffPathSelectedMinor_unit Q)
  obtain ⟨p, _, hp⟩ := (Finset.univ : Finset IJ).exists_min_image f
    ⟨p₀, Finset.mem_univ _⟩
  have hpTop := (hp p₀ (Finset.mem_univ _)).trans_lt hp₀
  have hUnit : IsUnit (Q.submatrix p.1 p.2) := by
    by_contra hn
    exact (ne_of_lt hpTop) (detOrder_eq_top_iff.mpr hn)
  obtain ⟨A, hA⟩ := hUnit
  refine ⟨p.1, p.2, A, hA, fun I J => ?_⟩
  rw [hA]
  exact hp (I, J) (Finset.mem_univ _)

end Minor

section Rectangular

variable {R m n r q : Type*} [DivisionRing R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The scalar selector of a list of row indices. -/
def rowPick (I : r → m) : Matrix r m R :=
  Matrix.of fun i j => if I i = j then 1 else 0

omit [Fintype n] [DecidableEq n] in
/-- Multiplying by a row selector takes the indicated rows. -/
theorem rowPick_mul (I : r → m) (Q : Matrix m n R) :
    rowPick I * Q = Q.submatrix I id := by
  refine Matrix.ext fun i j => ?_
  simp [rowPick, Matrix.mul_apply, ite_mul]

omit [Fintype m] [DecidableEq m] in
/-- Multiplying by the transpose of a selector takes the indicated columns. -/
theorem mul_rowPick_transpose (Q : Matrix m n R) (J : r → n) :
    Q * (rowPick J).transpose = Q.submatrix id J := by
  refine Matrix.ext fun i j => ?_
  simp [rowPick, Matrix.mul_apply, mul_ite]

variable {k : ℕ}

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The columns in a full-rank minor span exactly the column space of the whole matrix. -/
theorem minor_column_span (Q : Matrix m n R) (I : Fin k → m) (J : Fin k → n)
    (hUnit : IsUnit (Q.submatrix I J)) (hRank : rightRank Q = k) :
    LinearMap.range (mulVecRight (Q.submatrix id J)) = LinearMap.range (mulVecRight Q) := by
  have hle : LinearMap.range (mulVecRight (Q.submatrix id J)) ≤
      LinearMap.range (mulVecRight Q) := by
    rw [range_mulVecRight_eq_span, range_mulVecRight_eq_span]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨J j, rfl⟩
  apply Submodule.eq_of_le_of_finrank_le hle
  change rightRank Q ≤ rightRank (Q.submatrix id J)
  have hr : rightRank (Q.submatrix I J) = k :=
    (FPNormRank.rightRank_eq_iff_isUnit (Q.submatrix I J)).mpr hUnit
  exact hRank.le.trans (hr.ge.trans (rightRank_submatrix_le (Q.submatrix id J) I id))

omit [DecidableEq n] in
/-- The inverse minor gives a left inverse on the selected columns and reconstructs
all the columns of the original matrix. -/
theorem minor_projector (Q : Matrix m n R) (I : Fin k → m) (J : Fin k → n)
    (A : (Matrix (Fin k) (Fin k) R)ˣ) (hA : A.val = Q.submatrix I J)
    (hRank : rightRank Q = k) :
    let P : Matrix m (Fin k) R := Q.submatrix id J
    let S : Matrix (Fin k) m R := (A⁻¹).val * rowPick I
    (S * P : Matrix (Fin k) (Fin k) R) = 1 ∧ (P * S : Matrix m m R) * Q = Q := by
  let P : Matrix m (Fin k) R := Q.submatrix id J
  let S : Matrix (Fin k) m R := (A⁻¹).val * rowPick I
  have hSP : (S * P : Matrix (Fin k) (Fin k) R) = 1 := by
    change ((A⁻¹).val * rowPick I) * P = 1
    rw [Matrix.mul_assoc, rowPick_mul]
    change (A⁻¹).val * Q.submatrix I J = 1
    rw [← hA, A.inv_mul]
  change (S * P : Matrix (Fin k) (Fin k) R) = 1 ∧ (P * S : Matrix m m R) * Q = Q
  refine ⟨hSP, Matrix.ext fun i j => ?_⟩
  have hFull : IsUnit (Q.submatrix I J) := hA ▸ A.isUnit
  have hspan := minor_column_span Q I J hFull hRank
  have hcol : (fun i => Q i j) ∈ LinearMap.range (mulVecRight P) := by
    change (fun i => Q i j) ∈ LinearMap.range (mulVecRight (Q.submatrix id J))
    rw [hspan, range_mulVecRight_eq_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨x, hx⟩ := hcol
  change P *ᵥ x = fun i => Q i j at hx
  change ((P * S) *ᵥ fun i => Q i j) i = Q i j
  rw [← hx, Matrix.mulVec_mulVec, Matrix.mul_assoc, hSP, Matrix.mul_one, hx]

end Rectangular

end Counting.FixedJoin
