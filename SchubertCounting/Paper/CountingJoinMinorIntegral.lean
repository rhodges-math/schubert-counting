module

public import SchubertCounting.Paper.CountingJoinMinorOpposite
public import SchubertCounting.Paper.CountingJoinMinorSpace
public import SchubertCounting.Paper.CountingOrderPriceGraph

/-! # Integral coordinate witnesses from minimum-order full minors -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Order

variable {D m n q : Type*} [DivisionRing D] [Fintype m]

/-- Every lower bound for the orders obtained by applying a row functional to the columns of
the generating matrix also bounds its order on the target columns. -/
def columnOrderDominates (Q : Matrix m n (Laur D)) (Z : Matrix m q (Laur D)) : Prop :=
  ∀ (w : m → Laur D) (j : q) (a : WithTop ℤ),
    (∀ k, a ≤ ordL ((w ᵥ* Q) k)) → a ≤ ordL ((w ᵥ* Z) j)

/-- All the rows of the image of the target inherit any entrywise order bound of the
corresponding rows of the image of the generators. -/
theorem columnOrderDominates_mul {Q : Matrix m n (Laur D)} {Z : Matrix m q (Laur D)}
    (h : columnOrderDominates Q Z) {r : Type*} (W : Matrix r m (Laur D))
    (i : r) (j : q) (a : WithTop ℤ)
    (ha : ∀ k, a ≤ ordL ((W * Q) i k)) : a ≤ ordL ((W * Z) i j) :=
  h (W i) j a ha

end Order

section Minor

variable {D m n q : Type*} [DivisionRing D]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {r : ℕ}

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- The coordinates of all the columns in a minimum-order full minor are integral. -/
theorem minor_column_integral (Q : Matrix m n (Laur D))
    (I : Fin r → m) (J : Fin r → n) (A : (Matrix (Fin r) (Fin r) (Laur D))ˣ)
    (hA : A.val = Q.submatrix I J)
    (hMin : ∀ (I' : Fin r → m) (J' : Fin r → n),
      detOrder A.val ≤ detOrder (Q.submatrix I' J')) :
    IsIntMat ((A⁻¹).val * Q.submatrix I id) := by
  let B : Matrix n (Fin r) (Laur Dᵐᵒᵖ) := reverseLaur (Q.submatrix I id)
  let S : Matrix (Fin r) (Fin r) (Laur Dᵐᵒᵖ) := reverseLaur (A⁻¹).val
  have hB : B.submatrix J id = reverseLaur A.val := by
    rw [hA]
    rfl
  obtain ⟨a, ha⟩ := exists_isOrdDet A.isUnit
  have hInt : IsIntMat (B * S) := by
    apply OrderPrice.integral_graph_of_exchange B J S (a := a)
    · rw [hB, show S = reverseLaur (A⁻¹).val from rfl, ← reverseLaur_mul,
        A.inv_mul, reverseLaur_one]
    · rw [hB, show S = reverseLaur (A⁻¹).val from rfl, ← reverseLaur_mul,
        A.mul_inv, reverseLaur_one]
    · rw [hB]
      exact reverseLaur_ord ha
    · intro e j
      change (a : WithTop ℤ) ≤ detOrder (reverseLaur (Q.submatrix I (Function.update J j e)))
      rw [detOrder_reverseLaur, ← detOrder_eq_finite ha]
      exact hMin I (Function.update J j e)
  apply (reverseLaur_int _).mp
  rw [reverseLaur_mul]
  exact hInt

omit [Fintype m] [Fintype n] [DecidableEq n] in
/-- A row selector has integral coefficients. -/
theorem rowPick_integral {s : Type*} (I : s → m) :
    IsIntMat (rowPick (R := Laur D) I) := by
  intro i j
  change IsIntL (if I i = j then 1 else 0 : Laur D)
  split_ifs
  · exact isIntL_one
  · exact isIntL_zero

omit [Fintype n] [DecidableEq n] in
/-- The explicit coordinates of a target are integral in the selected minor. -/
theorem minor_integral_coordinates (Q : Matrix m n (Laur D)) (Z : Matrix m q (Laur D))
    (I : Fin r → m) (J : Fin r → n) (A : (Matrix (Fin r) (Fin r) (Laur D))ˣ)
    (hA : A.val = Q.submatrix I J)
    (hMin : ∀ (I' : Fin r → m) (J' : Fin r → n),
      detOrder A.val ≤ detOrder (Q.submatrix I' J'))
    (hDom : columnOrderDominates Q Z) :
    IsIntMat ((A⁻¹).val * Z.submatrix I id) := by
  let S : Matrix (Fin r) m (Laur D) := (A⁻¹).val * rowPick I
  have hSQ : IsIntMat (S * Q) := by
    change IsIntMat (((A⁻¹).val * rowPick I) * Q)
    rw [Matrix.mul_assoc, rowPick_mul]
    exact minor_column_integral Q I J A hA hMin
  have hSZ : IsIntMat (S * Z) := by
    intro i j
    apply isIntL_iff_ordL.mpr
    exact columnOrderDominates_mul hDom S i j 0
      (fun k => isIntL_iff_ordL.mp (hSQ i k))
  change IsIntMat (((A⁻¹).val * rowPick I) * Z) at hSZ
  rwa [Matrix.mul_assoc, rowPick_mul] at hSZ

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Every row functional annihilating the generating matrix also annihilates the target. -/
theorem columnOrderDominates_annihilates {Q : Matrix m n (Laur D)} {Z : Matrix m q (Laur D)}
    (hDom : columnOrderDominates Q Z) {s : Type*} (W : Matrix s m (Laur D))
    (hW : W * Q = 0) : W * Z = 0 := by
  refine Matrix.ext fun i j => ?_
  change (W * Z) i j = 0
  by_contra hn
  have hTop := columnOrderDominates_mul hDom W i j ⊤ (fun k => by simp [hW, ordL])
  rw [ordL_of_ne hn] at hTop
  exact WithTop.not_top_le_coe _ hTop

/-- Solve in a minimum-order full minor, then insert zero coordinates outside its selected
columns. The same witness reconstructs the target and has integral coefficients. -/
theorem minor_integral_witness (Q : Matrix m n (Laur D)) (Z : Matrix m q (Laur D))
    (I : Fin r → m) (J : Fin r → n) (A : (Matrix (Fin r) (Fin r) (Laur D))ˣ)
    (hA : A.val = Q.submatrix I J) (hRank : rightRank Q = r)
    (hMin : ∀ (I' : Fin r → m) (J' : Fin r → n),
      detOrder A.val ≤ detOrder (Q.submatrix I' J'))
    (hDom : columnOrderDominates Q Z) :
    let X : Matrix n q (Laur D) := (rowPick J).transpose * ((A⁻¹).val * Z.submatrix I id)
    IsIntMat X ∧ Q * X = Z := by
  let P : Matrix m (Fin r) (Laur D) := Q.submatrix id J
  let S : Matrix (Fin r) m (Laur D) := (A⁻¹).val * rowPick I
  let R : Matrix m m (Laur D) := 1 - P * S
  have hPS : (P * S : Matrix m m (Laur D)) * Q = Q :=
    (minor_projector Q I J A hA hRank).2
  have hRQ : R * Q = 0 := by
    change ((1 : Matrix m m (Laur D)) - P * S) * Q = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hPS, sub_self]
  have hRZ := columnOrderDominates_annihilates hDom R hRQ
  change ((1 : Matrix m m (Laur D)) - P * S) * Z = 0 at hRZ
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hRZ
  refine ⟨isIntMat_mul (fun i j => rowPick_integral J j i)
    (minor_integral_coordinates Q Z I J A hA hMin hDom), ?_⟩
  rw [← Matrix.mul_assoc, mul_rowPick_transpose]
  change P * ((A⁻¹).val * Z.submatrix I id) = Z
  rw [← rowPick_mul]
  simpa only [S, Matrix.mul_assoc] using hRZ.symm

end Minor

/-- A target with the row-functional order bounds belongs to the integral column span. -/
theorem exists_integral_right_witness {D q : Type*} [DivisionRing D] {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) (Laur D)) (Z : Matrix (Fin m) q (Laur D))
    (hDom : columnOrderDominates Q Z) :
    ∃ X : Matrix (Fin n) q (Laur D), IsIntMat X ∧ Q * X = Z := by
  obtain ⟨I, J, A, hA, hMin⟩ := exists_min_rank_minor Q
  exact ⟨_, minor_integral_witness Q Z I J A hA rfl hMin hDom⟩

end Counting.FixedJoin
