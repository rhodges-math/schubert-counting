module

public import SchubertCounting.Paper.CountingBitStep3Recover
public import SchubertCounting.Paper.CountingBitStepFactors

/-! # Lemma 8.21 and (8.22): integral witnesses at the probe tuple

Let `S = probeTuple T e` (Construction 8.12), `A` a pencil of size `1 ≤ a ≤ s` with `A(𝖦)`
invertible, `ε` a bit vector and `b ≥ a`. Then `A_ε(S)` is invertible and there are integral
`x_0`, `y` with (8.22): `(R ⊗ Id_p) x_0 = π^b A_ε(S)⁻¹ (η_c ⊗ Id_p)` and
`y (C ⊗ Id_p) = π^b (η_r ⊗ Id_p) A_ε(S)⁻¹` (the text takes `η_r = e_r^T`, `η_c = e_c`).

The proof follows the text: each column of `x_0` is given by Lemma 8.19; the order test (8.20)
for a row `θ` compares row `e` of `(θ ⊗ Id) A(T)⁻¹ (η_c ⊗ Id)` (whose least order is the
generic minimum, by Proposition 7.48 at `T`, since the initial matrix is invertible) with
`π^b` times an entry of `(θ ⊗ Id) A_ε(S)⁻¹ (η_c ⊗ Id)` (of order at least the new generic
minimum, by Proposition 7.48 at `S`), which is at most `a` smaller by Lemma 8.3.

The cited results enter as `OutputPreservation D T s H` (Proposition 7.48, including the
invertibility of `A(T)` and `A(S)`) and `BitBound D m H a` (Lemma 8.3).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n s H : ℕ}
  {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)}

/-- The order test of Lemma 8.21 for one entry: a lower bound of the generic output order read
at `T` is at most the order of `π^b` times an entry of the new output at the probe tuple. -/
theorem probe_order_test (hP : OutputPreservation D T s H) (hBit : BitBound D m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    {b : ℕ} (hb : a ≤ b) (ηr ηc : Fin a → Laur D) (c j : Fin ((m + 2) * n)) (L : WithTop ℤ)
    (hL : genOut A H ηr ηc ≠ 0 → L ≤ minOrd (tupOut A T ηr ηc)) :
    L ≤ ordL (piPow (b : ℤ) * tupOut (bitPencil ε A) (probeTuple T e) ηr ηc c j) := by
  obtain ⟨hA', hbit⟩ := hBit A ε hA
  obtain ⟨hzero, hord⟩ := hbit ηr ηc
  have hS' := ((probe_orders (e := e) hP ha has hA').2.2 ηr ηc).2.1
  by_cases hg : genOut A H ηr ηc = 0
  · have hg' : minOrd (tupOut (bitPencil ε A) (probeTuple T e) ηr ηc) = ⊤ := by
      rw [← hS', minOrd_eq_top]
      exact hzero.mpr hg
    rw [minOrd_eq_top.mp hg', Matrix.zero_apply, mul_zero, (ordL_eq_top).mpr rfl]
    exact le_top
  · obtain ⟨d, d', hd, hd', hdd⟩ := hord hg
    have hT := ((probe_orders (e := e) hP ha has hA).2.2 ηr ηc).1
    have hLd : L ≤ d := by
      rw [← hd, hT]
      exact hL hg
    refine hLd.trans (le_ordL_piPow_mul hb hdd ?_)
    rw [← hd', hS']
    exact minOrd_le_ordL _ c j

private theorem tupOut_ne_zero (hP : OutputPreservation D T s H) (ha : 1 ≤ a) (has : a ≤ s)
    (hA : IsUnit (genEval A H)) {ηr ηc : Fin a → Laur D} (hg : genOut A H ηr ηc ≠ 0) :
    tupOut A T ηr ηc ≠ 0 := by
  intro h
  apply hg
  rw [← minOrd_eq_top, ((hP.2 hP.1 T (fun _ _ _ h => h) ha has A hA).2.2 ηr ηc).1, minOrd_eq_top]
  exact h

/-- The order test (8.20) of Lemma 8.21 for the columns of `R` and every column
`π^b (Id_a ⊗ e_i^T) A_ε(S)⁻¹ (η_c ⊗ e_j)`. -/
theorem probe_col_test (hP : OutputPreservation D T s H) (hBit : BitBound D m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    {b : ℕ} (hb : a ≤ b) (ηc : Fin a → Laur D) (c j : Fin ((m + 2) * n)) :
    ColumnOrderTest (rowBlock A T ηc e)
      (colTarget b (Ring.inverse (tensMat (bitPencil ε A) (optLetter (probeTuple T e)))) ηc c
        j) := by
  intro θ
  rw [vecMul_rowBlock, dot_colTarget]
  refine probe_order_test hP hBit ha has hA ε hb θ ηc c j _ fun hg => ?_
  have hT := ((probe_orders (e := e) hP ha has hA).2.2 θ ηc).2.2 hg
  exact row_inf_le_minOrd (tupOut_ne_zero hP ha has hA hg) hT.2.1 e

/-- The row order test of Lemma 8.21 for the rows of `C` and every row
`π^b (η_r ⊗ e_i^T) A_ε(S)⁻¹ (Id_a ⊗ e_j)`. -/
theorem probe_row_test (hP : OutputPreservation D T s H) (hBit : BitBound D m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    {b : ℕ} (hb : a ≤ b) (ηr : Fin a → Laur D) (c' c : Fin ((m + 2) * n)) :
    RowOrderTest (colBlock A T ηr e)
      (rowTarget b (Ring.inverse (tensMat (bitPencil ε A) (optLetter (probeTuple T e)))) ηr c'
        c) := by
  intro θ
  rw [colBlock_mulVec, rowTarget_dot]
  refine probe_order_test hP hBit ha has hA ε hb ηr θ c' c _ fun hg => ?_
  have hT := ((probe_orders (e := e) hP ha has hA).2.2 ηr θ).2.2 hg
  exact col_inf_le_minOrd (tupOut_ne_zero hP ha has hA hg) hT.2.1 e

private theorem copyDiag_mul_cols {p : ℕ} (R : Matrix (Fin a) (Fin n) (Laur D))
    (xb : Fin p → Fin p → Fin n → Laur D) (k : Fin a) (c j : Fin p) :
    (copyDiag R * (Matrix.of fun q : Fin n × Fin p => fun j => xb q.2 j q.1 :
      Matrix (Fin n × Fin p) (Fin p) (Laur D)) : Matrix (Fin a × Fin p) (Fin p) (Laur D)) (k, c) j =
      (R *ᵥ xb c j) k := by
  simp [copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, mulVec, dotProduct, ite_mul]

private theorem rows_mul_copyDiag {p : ℕ} (C : Matrix (Fin n) (Fin a) (Laur D))
    (yb : Fin p → Fin p → Fin n → Laur D) (c' : Fin p) (k : Fin a) (c : Fin p) :
    ((Matrix.of fun c' (q : Fin n × Fin p) => yb c' q.2 q.1 :
      Matrix (Fin p) (Fin n × Fin p) (Laur D)) * copyDiag C :
        Matrix (Fin p) (Fin a × Fin p) (Laur D)) c' (k, c) =
      (yb c' c ᵥ* C) k := by
  simp [copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, vecMul, dotProduct, mul_ite]

/-- **Lemma 8.21** with **(8.22)**. Let `T` satisfy the conclusion of Proposition 7.48 for the
size bound `s` (`OutputPreservation`) and Lemma 8.3 hold for pencils of size `a`
(`BitBound`). Let `A` be an affine linear pencil of size `1 ≤ a ≤ s` over `𝔅(π)` with `A(𝖦)`
invertible, `R = rowBlock A T η_c e`, `C = colBlock A T η_r e` as in (8.11), and `S` the tuple
of Construction 8.12, of size `p = (m_* + 2) n`. For every bit vector `ε` and `b ≥ a`, the
matrix `A_ε(S)` is invertible and there are integral `x_0 ∈ Mat_{np×p}` and `y ∈ Mat_{p×np}`
with `(R ⊗ Id_p) x_0 = π^b A_ε(S)⁻¹ (η_c ⊗ Id_p)` and
`y (C ⊗ Id_p) = π^b (η_r ⊗ Id_p) A_ε(S)⁻¹`. -/
theorem probe_factors (hP : OutputPreservation D T s H) (hBit : BitBound D m H a)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    (ηr ηc : Fin a → Laur D) (b : ℕ) (hb : a ≤ b) :
    IsUnit (tensMat (bitPencil ε A) (optLetter (probeTuple T e))) ∧
    (∃ x : Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur D), IsIntMat x ∧
      copyDiag (rowBlock A T ηc e) * x =
        piScale (b : ℤ) (Ring.inverse (tensMat (bitPencil ε A) (optLetter (probeTuple T e))) *
          repeatCol ηc)) ∧
    (∃ y : Matrix (Fin ((m + 2) * n)) (Fin n × Fin ((m + 2) * n)) (Laur D), IsIntMat y ∧
      y * copyDiag (colBlock A T ηr e) =
        piScale (b : ℤ) (repeatRow ηr *
          Ring.inverse (tensMat (bitPencil ε A) (optLetter (probeTuple T e))))) := by
  refine ⟨(probe_orders (e := e) hP ha has (hBit A ε hA).1).2.1, ?_, ?_⟩
  · choose xb hxb using fun c j =>
      (integral_columns_iff _ _).mpr (probe_col_test (e := e) hP hBit ha has hA ε hb ηc c j)
    refine ⟨Matrix.of fun q j => xb q.2 j q.1, fun q j => (hxb q.2 j).1 q.1, ?_⟩
    refine Matrix.ext fun ⟨k, c⟩ j => ?_
    rw [copyDiag_mul_cols, (hxb c j).2]
    rfl
  · choose yb hyb using fun c' c =>
      (integral_rows_iff _ _).mpr (probe_row_test (e := e) hP hBit ha has hA ε hb ηr c' c)
    refine ⟨Matrix.of fun c' q => yb c' q.2 q.1, fun c' q => (hyb c' q.2).1 q.1, ?_⟩
    refine Matrix.ext fun c' ⟨k, c⟩ => ?_
    rw [rows_mul_copyDiag, (hyb c' c).2]
    rfl

end

end Counting.BitStep
