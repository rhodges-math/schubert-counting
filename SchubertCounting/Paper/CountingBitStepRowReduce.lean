module

public import SchubertCounting.Paper.CountingRankOrdElim
public import SchubertCounting.Paper.CountingRankLeadingTest
public import SchubertCounting.Paper.CountingRankOrdTrunc

/-! # Row reduction with pivots of least order

Row reduction of a matrix `R` over `D((π))` in which each pivot is a nonzero entry of least
order among the rows not yet used as pivot rows. The pivot row is divided by the pivot and the
pivot column is cleared in every other row by left multiples of the pivot row. Every pivot row
is then integral, and when no unused row has a nonzero entry, every row is integral. This is
the row reduction in the proof of Lemma 8.19.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix

variable {D : Type*} [DivisionRing D] {m n : Type*} [Fintype m] [DecidableEq m]

section Elementary

/-- The row operation adding `w i` times row `i₀` to each row `i`. -/
def rankOneOp (w : m → Laur D) (i₀ : m) : Matrix m m (Laur D) :=
  Matrix.of fun i k => (if i = k then 1 else 0) + if k = i₀ then w i else 0

/-- Applying `rankOneOp w i₀` adds `w i` times row `i₀` to row `i`. -/
theorem rankOneOp_mul {l : Type*} (w : m → Laur D) (i₀ : m) (X : Matrix m l (Laur D))
    (i : m) (j : l) : (rankOneOp w i₀ * X) i j = X i j + w i * X i₀ j := by
  simp [rankOneOp, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, ite_mul]

/-- Two row operations on the same row compose to a single one. -/
theorem rankOneOp_comp (w w' : m → Laur D) (i₀ : m) :
    rankOneOp w' i₀ * rankOneOp w i₀ = rankOneOp (fun i => w i + w' i * (1 + w i₀)) i₀ := by
  refine Matrix.ext fun i k => ?_
  rw [rankOneOp_mul]
  simp only [rankOneOp, Matrix.of_apply]
  by_cases hk : k = i₀
  · simp only [hk, ite_true]
    rw [add_assoc]
  · simp [hk, Ne.symm hk]

omit [Fintype m] in
/-- The trivial row operation is the identity. -/
theorem rankOneOp_zero (i₀ : m) : rankOneOp (0 : m → Laur D) i₀ = 1 := by
  refine Matrix.ext fun i k => ?_
  simp [rankOneOp, Matrix.one_apply]

/-- The weights that divide row `i₀` by `p = M i₀ j₀` and clear column `j₀` elsewhere. -/
noncomputable def pivotWeight {n : Type*} (M : Matrix m n (Laur D)) (i₀ : m) (j₀ : n)
    (i : m) : Laur D :=
  if i = i₀ then (M i₀ j₀)⁻¹ - 1 else -(M i j₀ * (M i₀ j₀)⁻¹)

/-- The weights of the inverse operation. -/
def pivotWeightInv {n : Type*} (M : Matrix m n (Laur D)) (i₀ : m) (j₀ : n) (i : m) :
    Laur D :=
  if i = i₀ then M i₀ j₀ - 1 else M i j₀

variable {n : Type*}

private theorem cancel_left_aux {R : Type*} [DivisionRing R] (a p : R) (hp : p ≠ 0) :
    a + -(a * p⁻¹) * p = 0 := by
  rw [neg_mul, mul_assoc, inv_mul_cancel₀ hp, mul_one, add_neg_cancel]

private theorem clear_aux {R : Type*} [Ring R] (x a q c : R) :
    x + -(a * q) * c = x - a * (q * c) := by
  rw [neg_mul, mul_assoc, sub_eq_add_neg]

/-- The operation with `pivotWeightInv` undoes the operation with `pivotWeight`. -/
theorem pivotWeight_left_inv (M : Matrix m n (Laur D)) {i₀ : m} {j₀ : n}
    (hp : M i₀ j₀ ≠ 0) :
    rankOneOp (pivotWeightInv M i₀ j₀) i₀ * rankOneOp (pivotWeight M i₀ j₀) i₀ = 1 := by
  rw [rankOneOp_comp, ← rankOneOp_zero i₀]
  congr 1
  funext i
  have h1 : (1 : Laur D) + pivotWeight M i₀ j₀ i₀ = (M i₀ j₀)⁻¹ := by
    rw [pivotWeight, ite_eq_left rfl, add_sub_cancel]
  rw [h1]
  by_cases hi : i = i₀
  · subst hi
    rw [pivotWeight, pivotWeightInv, ite_eq_left rfl, ite_eq_left rfl, Pi.zero_apply, sub_mul,
      mul_inv_cancel₀ hp, one_mul]
    abel
  · simp [pivotWeight, pivotWeightInv, hi]

/-- The operation with `pivotWeight` undoes the operation with `pivotWeightInv`. -/
theorem pivotWeight_right_inv (M : Matrix m n (Laur D)) {i₀ : m} {j₀ : n}
    (hp : M i₀ j₀ ≠ 0) :
    rankOneOp (pivotWeight M i₀ j₀) i₀ * rankOneOp (pivotWeightInv M i₀ j₀) i₀ = 1 := by
  rw [rankOneOp_comp, ← rankOneOp_zero i₀]
  congr 1
  funext i
  have h1 : (1 : Laur D) + pivotWeightInv M i₀ j₀ i₀ = M i₀ j₀ := by
    rw [pivotWeightInv, ite_eq_left rfl, add_sub_cancel]
  rw [h1]
  by_cases hi : i = i₀
  · subst hi
    rw [pivotWeight, pivotWeightInv, ite_eq_left rfl, ite_eq_left rfl, Pi.zero_apply, sub_mul,
      inv_mul_cancel₀ hp, one_mul]
    abel
  · rw [pivotWeight, pivotWeightInv, ite_eq_right hi, ite_eq_right hi, Pi.zero_apply]
    exact cancel_left_aux _ _ hp

/-- The entries after one pivot step. -/
theorem pivot_step_apply (M : Matrix m n (Laur D)) (i₀ : m) (j₀ : n) (i : m) (j : n) :
    (rankOneOp (pivotWeight M i₀ j₀) i₀ * M) i j =
      if i = i₀ then (M i₀ j₀)⁻¹ * M i₀ j else M i j - M i j₀ * ((M i₀ j₀)⁻¹ * M i₀ j) := by
  rw [rankOneOp_mul]
  by_cases hi : i = i₀
  · subst hi
    rw [pivotWeight, ite_eq_left rfl, ite_eq_left rfl, sub_mul, one_mul]
    abel
  · rw [pivotWeight, ite_eq_right hi, ite_eq_right hi]
    exact clear_aux _ _ _ _

end Elementary

section State

variable {n : Type*}

/-- A partial row reduction of `R`: the accumulated row operations `W` with inverse `W'`, and
the pivots found so far, as pairs of a row and a column. Distinct pivots lie in distinct rows,
every pivot row of `W R` is integral, and every pivot column of `W R` is the standard basis
column of its pivot row. -/
structure PivotState (R : Matrix m n (Laur D)) where
  /-- The accumulated row operations. -/
  W : Matrix m m (Laur D)
  /-- The inverse of the accumulated row operations. -/
  W' : Matrix m m (Laur D)
  inv_mul : W' * W = 1
  mul_inv : W * W' = 1
  /-- The pivots, as pairs of a row and a column. -/
  piv : Finset (m × n)
  row_inj : ∀ p ∈ piv, ∀ q ∈ piv, p.1 = q.1 → p = q
  row_int : ∀ p ∈ piv, ∀ j, IsIntL ((W * R) p.1 j)
  col_unit : ∀ p ∈ piv, ∀ i, (W * R) i p.2 = if i = p.1 then 1 else 0

variable {R : Matrix m n (Laur D)}

/-- The pivot rows. -/
def PivotState.rows (S : PivotState R) : Finset m := S.piv.image Prod.fst

/-- The reduction is complete when every row that is not a pivot row is zero. -/
def PivotState.Complete (S : PivotState R) : Prop :=
  ∀ i, i ∉ S.rows → ∀ j, (S.W * R) i j = 0

/-- Distinct pivots lie in distinct rows. -/
theorem PivotState.card_rows (S : PivotState R) : S.rows.card = S.piv.card :=
  Finset.card_image_of_injOn fun p hp q hq h => S.row_inj p hp q hq h

/-- The state before any row operation. -/
def PivotState.initial (R : Matrix m n (Laur D)) : PivotState R where
  W := 1
  W' := 1
  inv_mul := Matrix.one_mul 1
  mul_inv := Matrix.one_mul 1
  piv := ∅
  row_inj := by simp
  row_int := by simp
  col_unit := by simp

/-- One step of the reduction: a nonzero entry of least order among the unused rows becomes a
new pivot. The new pivot row is integral by the choice of pivot, and the earlier pivot rows stay
integral because the entries cleared in them are integral. -/
theorem PivotState.step [DecidableEq n] (S : PivotState R) {i₀ : m} {j₀ : n}
    (hi₀ : i₀ ∉ S.rows) (hp : (S.W * R) i₀ j₀ ≠ 0)
    (hmin : ∀ i ∉ S.rows, ∀ j, (S.W * R) i j ≠ 0 →
      ordZ ((S.W * R) i₀ j₀) ≤ ordZ ((S.W * R) i j)) :
    ∃ S' : PivotState R, S'.piv = insert (i₀, j₀) S.piv := by
  set M := S.W * R with hM
  set p := M i₀ j₀
  let E := rankOneOp (pivotWeight M i₀ j₀) i₀
  let E' := rankOneOp (pivotWeightInv M i₀ j₀) i₀
  have hEM : (E * S.W) * R = E * M := by rw [Matrix.mul_assoc]
  have hentry := pivot_step_apply M i₀ j₀
  have hne : ∀ q ∈ S.piv, q.1 ≠ i₀ := fun q hq h =>
    hi₀ (Finset.mem_image.mpr ⟨q, hq, h⟩)
  have hnew : ∀ j, IsIntL (p⁻¹ * M i₀ j) := fun j =>
    (isIntL_mul_inv_of_le hp fun hx => hmin i₀ hi₀ j hx).2
  refine ⟨⟨E * S.W, S.W' * E', ?_, ?_, insert (i₀, j₀) S.piv, ?_, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc E' E, pivotWeight_left_inv M hp, Matrix.one_mul,
      S.inv_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.W S.W', S.mul_inv, Matrix.one_mul,
      pivotWeight_right_inv M hp]
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · exact absurd hab.symm (hne b hb)
    · exact absurd hab (hne a ha)
    · exact S.row_inj a ha b hb hab
  · intro q hq j
    rw [hEM, hentry]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [ite_eq_left rfl]
      exact hnew j
    · rw [ite_eq_right (hne q hq)]
      exact isIntL_sub (S.row_int q hq j) (isIntL_mul (S.row_int q hq j₀) (hnew j))
  · intro q hq i
    rw [hEM, hentry]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · by_cases hi : i = i₀
      · rw [ite_eq_left hi, ite_eq_left hi, inv_mul_cancel₀ hp]
      · rw [ite_eq_right hi, ite_eq_right hi, inv_mul_cancel₀ hp, mul_one, sub_self]
    · have h0 : M i₀ q.2 = 0 := by
        rw [hM, S.col_unit q hq i₀, ite_eq_right (Ne.symm (hne q hq))]
      by_cases hi : i = i₀
      · rw [ite_eq_left hi, h0, mul_zero, hi, ite_eq_right (Ne.symm (hne q hq))]
      · rw [ite_eq_right hi, h0, mul_zero, mul_zero, sub_zero, hM, S.col_unit q hq i]

/-- The reduction terminates with every row integral or zero. -/
theorem PivotState.exists_complete [Fintype n] [DecidableEq n] (R : Matrix m n (Laur D)) :
    ∃ S : PivotState R, S.Complete := by
  classical
  suffices h : ∀ (k : ℕ) (S : PivotState R), Fintype.card m - S.piv.card ≤ k →
      ∃ S' : PivotState R, S'.Complete from h _ (PivotState.initial R) le_rfl
  intro k
  induction k with
  | zero =>
    intro S hk
    by_cases hc : S.Complete
    · exact ⟨S, hc⟩
    · exfalso
      simp only [PivotState.Complete, not_forall] at hc
      obtain ⟨i, hi, -⟩ := hc
      have hlt := Finset.card_lt_univ_of_notMem hi
      rw [S.card_rows] at hlt
      omega
  | succ k ih =>
    intro S hk
    by_cases hc : S.Complete
    · exact ⟨S, hc⟩
    · simp only [PivotState.Complete, not_forall] at hc
      obtain ⟨i, hi, j, hij⟩ := hc
      let cand := Finset.univ.filter fun q : m × n => q.1 ∉ S.rows ∧ (S.W * R) q.1 q.2 ≠ 0
      have hcand : cand.Nonempty := ⟨(i, j), by simp [cand, hi, hij]⟩
      obtain ⟨⟨i₀, j₀⟩, hq, hmin⟩ :=
        cand.exists_min_image (fun q => ordZ ((S.W * R) q.1 q.2)) hcand
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨S', hS'⟩ := S.step hq.1 hq.2 fun i' hi' j' hj' =>
        hmin (i', j') (by simp [cand, hi', hj'])
      apply ih S'
      have hnot : (i₀, j₀) ∉ S.piv := fun h => hq.1 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
      rw [hS', Finset.card_insert_of_notMem hnot]
      omega

end State

end Counting.BitStep
