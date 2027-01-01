module

public import SchubertCounting.Paper.CountingBitStepWitness

/-! # Lemma 8.21: integral factors of the updated inverse

The identities (8.22) `π^b A'(S)⁻¹ (Id_p ⊗ η_c) = (Id_p ⊗ R) x` and
`π^b (Id_p ⊗ η_r) A'(S)⁻¹ = y (Id_p ⊗ C)` with integral `x`, `y`, block by block from Lemma 8.19,
including the choice of blocks `x_J = R_{I,J}⁻¹ z_I` (zero off `J`) and its row analogue.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n H p : ℕ}

/-- Block `(c, j)` of `π^b X (Id ⊗ η_c)`, a column of length `a`. -/
def colTarget (b : ℕ) (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur D))
    (ηc : Fin a → Laur D) (c j : Fin p) : Fin a → Laur D :=
  fun k => piScale (b : ℤ) (X * repeatCol ηc) (k, c) j

/-- Block `(c', c)` of `π^b (Id ⊗ η_r) X`, a row of length `a`. -/
def rowTarget (b : ℕ) (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur D))
    (ηr : Fin a → Laur D) (c' c : Fin p) : Fin a → Laur D :=
  fun k => piScale (b : ℤ) (repeatRow ηr * X) c' (k, c)

/-- `θ` times a column block is `π^b` times an entry of the output for `θ, η_c`. -/
theorem dot_colTarget (b : ℕ) (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur D))
    (θ ηc : Fin a → Laur D) (c j : Fin p) :
    θ ⬝ᵥ colTarget b X ηc c j =
      piPow (b : ℤ) * (repeatRow θ * X * repeatCol ηc : Matrix (Fin p) (Fin p) (Laur D)) c j := by
  rw [← congrFun (vecMul_rightSlice X θ ηc c) j]
  simp only [colTarget, piScale, Matrix.of_apply, dotProduct, vecMul, rightSlice,
    Matrix.submatrix_apply, id, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← piPow_comm, mul_assoc]

/-- A row block times `θ` is `π^b` times an entry of the output for `η_r, θ`. -/
theorem rowTarget_dot (b : ℕ) (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur D))
    (ηr θ : Fin a → Laur D) (c' c : Fin p) :
    rowTarget b X ηr c' c ⬝ᵥ θ =
      piPow (b : ℤ) * (repeatRow ηr * X * repeatCol θ : Matrix (Fin p) (Fin p) (Laur D)) c' c := by
  rw [← congrFun (leftSlice_mulVec X ηr θ c) c']
  simp only [rowTarget, piScale, Matrix.of_apply, dotProduct, mulVec, leftSlice,
    Matrix.submatrix_apply, id, Finset.mul_sum, mul_assoc]

variable {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} {S : Fin m → Matrix (Fin p) (Fin p) K}

private theorem ne_zero_of_gen (hO : OutputOrders D T H a) (hA : IsUnit (genEval A H))
    {ηr ηc : Fin a → Laur D} (hg : genOut A H ηr ηc ≠ 0) : tupOut A T ηr ηc ≠ 0 := by
  intro h
  apply hg
  rw [← minOrd_eq_top, ((hO A hA).2 ηr ηc 0).1, minOrd_eq_top]
  exact h

/-- The order test (8.20) for the block row `R` and every column block of
`π^b A'(S)⁻¹ (Id ⊗ η_c)`. -/
theorem col_test (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (hS : TablePoint T e S)
    {b : ℕ} (hb : a ≤ b) (ηc : Fin a → Laur D) (c j : Fin p) :
    ColumnOrderTest (rowBlock A T ηc e)
      (colTarget b (Ring.inverse (tensMat (bitPencil ε A) (optLetter S))) ηc c j) := by
  intro θ
  rw [vecMul_rowBlock, dot_colTarget]
  refine block_order_test hO hBit hA ε hS hb θ ηc c j _ fun hg => ?_
  have hT := tablePoint_orders hO hA (TablePoint.base (e := e)) θ ηc
  exact row_inf_le_minOrd (ne_zero_of_gen hO hA hg) (hT.2.2 hg) e

/-- The row order test of Lemma 8.19 for the block column `C` and every row block of
`π^b (Id ⊗ η_r) A'(S)⁻¹`. -/
theorem row_test (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (hS : TablePoint T e S)
    {b : ℕ} (hb : a ≤ b) (ηr : Fin a → Laur D) (c' c : Fin p) :
    RowOrderTest (colBlock A T ηr e)
      (rowTarget b (Ring.inverse (tensMat (bitPencil ε A) (optLetter S))) ηr c' c) := by
  intro θ
  rw [colBlock_mulVec, rowTarget_dot]
  refine block_order_test hO hBit hA ε hS hb ηr θ c' c _ fun hg => ?_
  have hT := tablePoint_orders hO hA (TablePoint.base (e := e)) ηr θ
  exact col_inf_le_minOrd (ne_zero_of_gen hO hA hg) (hT.2.2 hg) e

private theorem copyDiag_mul_blocks (R : Matrix (Fin a) (Fin n) (Laur D))
    (xb : Fin p → Fin p → Fin n → Laur D) (k : Fin a) (c j : Fin p) :
    (copyDiag R * (Matrix.of fun q : Fin n × Fin p => fun j => xb q.2 j q.1 :
      Matrix (Fin n × Fin p) (Fin p) (Laur D)) : Matrix (Fin a × Fin p) (Fin p) (Laur D)) (k, c) j =
      (R *ᵥ xb c j) k := by
  simp [copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, mulVec, dotProduct, ite_mul]

private theorem blocks_mul_copyDiag (C : Matrix (Fin n) (Fin a) (Laur D))
    (yb : Fin p → Fin p → Fin n → Laur D) (c' : Fin p) (k : Fin a) (c : Fin p) :
    ((Matrix.of fun c' (q : Fin n × Fin p) => yb c' q.2 q.1 :
      Matrix (Fin p) (Fin n × Fin p) (Laur D)) * copyDiag C :
        Matrix (Fin p) (Fin a × Fin p) (Laur D)) c' (k, c) =
      (yb c' c ᵥ* C) k := by
  simp [copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, vecMul, dotProduct, mul_ite]

/-- **Lemma 8.21.** For `S ∈ 𝒯` of size `p` and `b ≥ a` there are integral matrices `x` and `y`
with **(8.22)** `π^b A'(S)⁻¹ (Id_p ⊗ η_c) = (Id_p ⊗ R) x` and
`π^b (Id_p ⊗ η_r) A'(S)⁻¹ = y (Id_p ⊗ C)`. -/
theorem bit_factors (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (ηr ηc : Fin a → Laur D)
    (hS : TablePoint T e S) (b : ℕ) (hb : a ≤ b) :
    (∃ x : Matrix (Fin n × Fin p) (Fin p) (Laur D), IsIntMat x ∧
      piScale (b : ℤ) (Ring.inverse (tensMat (bitPencil ε A) (optLetter S)) * repeatCol ηc :
        Matrix (Fin a × Fin p) (Fin p) (Laur D)) =
        copyDiag (rowBlock A T ηc e) * x) ∧
    (∃ y : Matrix (Fin p) (Fin n × Fin p) (Laur D), IsIntMat y ∧
      piScale (b : ℤ) (repeatRow ηr * Ring.inverse (tensMat (bitPencil ε A) (optLetter S)) :
        Matrix (Fin p) (Fin a × Fin p) (Laur D)) =
        y * copyDiag (colBlock A T ηr e)) := by
  constructor
  · choose xb hxb using fun c j =>
      (integral_columns_iff _ _).mpr (col_test hO hBit hA ε hS hb ηc c j)
    refine ⟨Matrix.of fun q j => xb q.2 j q.1, fun q j => (hxb q.2 j).1 q.1, ?_⟩
    refine Matrix.ext fun ⟨k, c⟩ j => ?_
    rw [copyDiag_mul_blocks, (hxb c j).2]
    rfl
  · choose yb hyb using fun c' c =>
      (integral_rows_iff _ _).mpr (row_test hO hBit hA ε hS hb ηr c' c)
    refine ⟨Matrix.of fun c' q => yb c' q.2 q.1, fun c' q => (hyb c' q.2).1 q.1, ?_⟩
    refine Matrix.ext fun c' ⟨k, c⟩ => ?_
    rw [blocks_mul_copyDiag, (hyb c' c).2]
    rfl

/-- **Lemma 8.21**, with the choice of blocks: with an invertible submatrix `R_{I,J}` of size
the rank of `R`, every `x` whose blocks are `x_J = R_{I,J}⁻¹ z_I` and zero off `J` satisfies (8.22).
If `R = 0`, the rank is `0` and `x = 0`. -/
theorem bit_factors_cols (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (ηc : Fin a → Laur D)
    (hS : TablePoint T e S) (b : ℕ) (hb : a ≤ b) :
    let X := Ring.inverse (tensMat (bitPencil ε A) (optLetter S))
    ∃ (r : ℕ) (I : Fin r → Fin a) (J : Fin r → Fin n) (P : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      P.val = (rowBlock A T ηc e).submatrix I J ∧ Function.Injective J ∧
      ∀ x : Matrix (Fin n × Fin p) (Fin p) (Laur D),
        (∀ c j k, x (J k, c) j = ((P⁻¹).val *ᵥ fun k => colTarget b X ηc c j (I k)) k) →
        (∀ c j i, i ∉ Set.range J → x (i, c) j = 0) →
        IsIntMat x ∧ piScale (b : ℤ) (X * repeatCol ηc : Matrix (Fin a × Fin p) (Fin p) (Laur D)) =
          copyDiag (rowBlock A T ηc e) * x := by
  intro X
  obtain ⟨I, J, P, hP, hJ, hclaim⟩ := integral_columns_pivots (rowBlock A T ηc e) _ rfl
  refine ⟨_, I, J, P, hP, hJ, fun x hx hx0 => ?_⟩
  have hblk := fun c j => hclaim _ (col_test hO hBit hA ε hS hb ηc c j) (fun i => x (i, c) j)
    (hx c j) (fun i hi => hx0 c j i hi)
  refine ⟨fun q j => (hblk q.2 j).1 q.1, Matrix.ext fun ⟨k, c⟩ j => ?_⟩
  have h := copyDiag_mul_blocks (rowBlock A T ηc e) (fun c j i => x (i, c) j) k c j
  rw [show (Matrix.of fun q : Fin n × Fin p => fun j => x (q.1, q.2) j) = x from rfl] at h
  rw [h, (hblk c j).2]
  rfl

/-- **Lemma 8.21**, with the row choice of blocks: with an invertible submatrix `C_{I,J}` of size
the rank of `C`, every `y` with blocks `y_I = z_J C_{I,J}⁻¹` and zero off `I` satisfies (8.22). If
`C = 0`, the rank is `0` and `y = 0`. -/
theorem bit_factors_rows (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (ηr : Fin a → Laur D)
    (hS : TablePoint T e S) (b : ℕ) (hb : a ≤ b) :
    let X := Ring.inverse (tensMat (bitPencil ε A) (optLetter S))
    ∃ (r : ℕ) (I : Fin r → Fin n) (J : Fin r → Fin a) (P : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      P.val = (colBlock A T ηr e).submatrix I J ∧ Function.Injective I ∧
      ∀ y : Matrix (Fin p) (Fin n × Fin p) (Laur D),
        (∀ c' c k, y c' (I k, c) = ((fun k => rowTarget b X ηr c' c (J k)) ᵥ* (P⁻¹).val) k) →
        (∀ c' c i, i ∉ Set.range I → y c' (i, c) = 0) →
        IsIntMat y ∧ piScale (b : ℤ) (repeatRow ηr * X : Matrix (Fin p) (Fin a × Fin p) (Laur D)) =
          y * copyDiag (colBlock A T ηr e) := by
  intro X
  obtain ⟨I, J, P, hP, hI, hclaim⟩ := integral_rows_pivots (colBlock A T ηr e) _ rfl
  refine ⟨_, I, J, P, hP, hI, fun y hy hy0 => ?_⟩
  have hblk := fun c' c => hclaim _ (row_test hO hBit hA ε hS hb ηr c' c)
    (fun i => y c' (i, c)) (hy c' c) (fun i hi => hy0 c' c i hi)
  refine ⟨fun c' q => (hblk c' q.2).1 q.1, Matrix.ext fun c' ⟨k, c⟩ => ?_⟩
  have h := blocks_mul_copyDiag (colBlock A T ηr e) (fun c' c i => y c' (i, c)) c' k c
  rw [show (Matrix.of fun c' (q : Fin n × Fin p) => y c' (q.1, q.2)) = y from rfl] at h
  rw [h, (hblk c' c).2]
  rfl

end

end Counting.BitStep
