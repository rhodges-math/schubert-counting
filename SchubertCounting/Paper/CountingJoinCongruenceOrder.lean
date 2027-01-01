module

public import SchubertCounting.Paper.CountingJoinCongruenceCopies
public import SchubertCounting.Paper.CountingCoeffCompressLaurent
public import SchubertCounting.Paper.CountingDigitsStrict

/-! # Turning output-order bounds into the two functional comparisons -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Orders

variable {D : Type} [DivisionRing D] {α β : Type*} [Fintype α] [DecidableEq α]

/-- The original and updated outputs both vanish, or the original has an invertible
initial coefficient and its order bounds every entry of the scaled updated output. -/
def OutputOrderDominates (P : Matrix α α (Laur D)) (Z : Matrix β β (Laur D)) : Prop :=
  (P = 0 ∧ Z = 0) ∨
    ∃ d : ℤ, IsUnit (laurCoeffMat P d) ∧ ∀ i j, (d : WithTop ℤ) ≤ ordL (Z i j)

private theorem exists_row_entry_of_isUnit (A : Matrix α α D) (hA : IsUnit A) (i : α) :
    ∃ j, A i j ≠ 0 := by
  obtain ⟨B, rfl⟩ := hA
  by_contra h
  push Not at h
  have hz : (B.val * (B⁻¹).val) i i = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [h j, zero_mul]
  rw [B.mul_inv, Matrix.one_apply_eq] at hz
  exact one_ne_zero hz

private theorem exists_col_entry_of_isUnit (A : Matrix α α D) (hA : IsUnit A) (j : α) :
    ∃ i, A i j ≠ 0 := by
  obtain ⟨B, rfl⟩ := hA
  by_contra h
  push Not at h
  have hz : ((B⁻¹).val * B.val) j j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]
  rw [B.inv_mul, Matrix.one_apply_eq] at hz
  exact one_ne_zero hz

private theorem ordL_le_of_coeff_ne {x : Laur D} {d : ℤ} (h : coeffL x d ≠ 0) :
    ordL x ≤ (d : WithTop ℤ) := by
  have hn : x ≠ 0 := fun hz => h (by rw [hz, coeffL_zero])
  rw [ordL_of_ne hn, WithTop.coe_le_coe]
  exact ordZ_le h

/-- A lower bound on the chosen row of the original output bounds the entire updated output. -/
theorem OutputOrderDominates.of_row {P : Matrix α α (Laur D)} {Z : Matrix β β (Laur D)}
    (h : OutputOrderDominates P Z) (e : α) (a : WithTop ℤ)
    (ha : ∀ j, a ≤ ordL (P e j)) (i j : β) : a ≤ ordL (Z i j) := by
  rcases h with ⟨_, rfl⟩ | ⟨d, hLead, hZ⟩
  · simp [ordL]
  · obtain ⟨k, hk⟩ := exists_row_entry_of_isUnit _ hLead e
    exact (ha k).trans ((ordL_le_of_coeff_ne hk).trans (hZ i j))

/-- A lower bound on the chosen column of the original output bounds the entire updated output. -/
theorem OutputOrderDominates.of_col {P : Matrix α α (Laur D)} {Z : Matrix β β (Laur D)}
    (h : OutputOrderDominates P Z) (e : α) (a : WithTop ℤ)
    (ha : ∀ i, a ≤ ordL (P i e)) (i j : β) : a ≤ ordL (Z i j) := by
  rcases h with ⟨_, rfl⟩ | ⟨d, hLead, hZ⟩
  · simp [ordL]
  · obtain ⟨k, hk⟩ := exists_col_entry_of_isUnit _ hLead e
    exact (ha k).trans ((ordL_le_of_coeff_ne hk).trans (hZ i j))

/-- If the order can fall by at most the scaling budget, scaling the updated output
establishes the comparison. -/
theorem outputOrderDominates_of_shift {P : Matrix α α (Laur D)} {Z : Matrix β β (Laur D)}
    (b : ℤ)
    (h : (P = 0 ∧ Z = 0) ∨ ∃ d d' : ℤ, IsUnit (laurCoeffMat P d) ∧
      (∀ i j, (d' : WithTop ℤ) ≤ ordL (Z i j)) ∧ d ≤ b + d') :
    OutputOrderDominates P (piScale b Z) := by
  rcases h with ⟨hP, rfl⟩ | ⟨d, d', hLead, hZ, hShift⟩
  · exact Or.inl ⟨hP, Matrix.ext fun i j => by simp [piScale]⟩
  · refine Or.inr ⟨d, hLead, fun i j => ?_⟩
    change (d : WithTop ℤ) ≤ ordL (piPow b * Z i j)
    by_cases hij : Z i j = 0
    · simp [hij, ordL]
    · have hb : (piPow b : Laur D) ≠ 0 := piPow_ne_zero' b
      have hdz := hZ i j
      rw [ordL_of_ne hij, WithTop.coe_le_coe] at hdz
      rw [ordL_of_ne (mul_ne_zero hb hij), (ordZ_mul hb hij).1, ordZ_piPow, WithTop.coe_le_coe]
      omega

end Orders

section Functionals

variable {D : Type} [DivisionRing D] {α β : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {s : ℕ}

private theorem sliceVecMul_piScale {q : Type*} (W : Matrix (Fin s × β) q (Laur D))
    (w : Fin s → Laur D) (b : ℤ) (a : β) (j : q) :
    (w ᵥ* (piScale b W).submatrix (fun i => (i, a)) id) j =
      piScale b (repeatRow w * W) a j := by
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
    id_eq, piScale, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, repeatRow,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← piPow_comm b (w i), mul_assoc]

private theorem sliceMulVec_piScale {p : Type*} (W : Matrix p (Fin s × β) (Laur D))
    (w : Fin s → Laur D) (b : ℤ) (a : β) (i : p) :
    (((piScale b W).submatrix id (fun j => (j, a))) *ᵥ w) i =
      piScale b (W * repeatCol w) i a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, piScale, Matrix.of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, repeatCol, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

/-- The old order at a fixed tuple determines the right-span comparison at each target copy. -/
theorem columnOrderDominates_of_outputOrder
    (J : Matrix (Fin s × α) (Fin s × α) (Laur D))
    (A : Matrix (Fin s × β) (Fin s × β) (Laur D))
    (v : Fin s → Laur D) (e : α) (b : ℤ)
    (h : ∀ w : Fin s → Laur D, OutputOrderDominates (repeatRow w * J * repeatCol v)
      (piScale b (repeatRow w * A * repeatCol v))) (a : β) :
    columnOrderDominates (rightSlice e (J * repeatCol v))
      ((piScale b (A * repeatCol v)).submatrix (fun i => (i, a)) id) := by
  intro w j d hd
  rw [sliceVecMul_piScale, ← Matrix.mul_assoc]
  refine (h w).of_row e d (fun k => ?_) a j
  have he := row_mul_rightSlice w (J * repeatCol v) e
  have hk := congrArg (fun R : Matrix Unit α (Laur D) => R () k) he
  change (w ᵥ* rightSlice e (J * repeatCol v)) k =
    (repeatRow w * (J * repeatCol v) : Matrix α α (Laur D)) e k at hk
  rw [Matrix.mul_assoc, ← hk]
  exact hd k

/-- The old order at a fixed tuple determines the left-span comparison at each target copy. -/
theorem rowOrderDominates_of_outputOrder
    (J : Matrix (Fin s × α) (Fin s × α) (Laur D))
    (A : Matrix (Fin s × β) (Fin s × β) (Laur D))
    (u : Fin s → Laur D) (e : α) (b : ℤ)
    (h : ∀ w : Fin s → Laur D, OutputOrderDominates (repeatRow u * J * repeatCol w)
      (piScale b (repeatRow u * A * repeatCol w))) (a : β) :
    rowOrderDominates (leftSlice e (repeatRow u * J))
      ((piScale b (repeatRow u * A)).submatrix id (fun j => (j, a))) := by
  intro w i d hd
  rw [sliceMulVec_piScale]
  refine (h w).of_col e d (fun k => ?_) i a
  have he := leftSlice_mul_col (repeatRow u * J) w e
  have hk := congrArg (fun R : Matrix α Unit (Laur D) => R k ()) he
  change (leftSlice e (repeatRow u * J) *ᵥ w) k =
    (repeatRow u * J * repeatCol w : Matrix α α (Laur D)) k e at hk
  rw [← hk]
  exact hd k

end Functionals

end Counting.FixedJoin
