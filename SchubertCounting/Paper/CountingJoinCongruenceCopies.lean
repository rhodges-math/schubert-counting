module

public import SchubertCounting.Paper.CountingJoinMinorIntegral
public import SchubertCounting.Paper.CountingFixedJoinAssembly
public import SchubertCounting.Paper.CountingJoinCongruence

/-! # Integral left and right witnesses on repeated copies -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix MulOpposite

section Dual

variable {D m n q : Type*} [DivisionRing D] [Fintype n]

/-- Column functionals give the dual entrywise order comparison. -/
def rowOrderDominates (F : Matrix m n (Laur D)) (Z : Matrix q n (Laur D)) : Prop :=
  ∀ (w : n → Laur D) (i : q) (a : WithTop ℤ),
    (∀ j, a ≤ ordL ((F *ᵥ w) j)) → a ≤ ordL ((Z *ᵥ w) i)

private theorem vecMul_reverseLaur (F : Matrix m n (Laur D)) (w : n → Laur Dᵐᵒᵖ) (j : m) :
    (w ᵥ* reverseLaur F) j =
      laurOpp D (op ((F *ᵥ fun i => unop ((laurOpp D).symm (w i))) j)) := by
  let v := fun i => unop ((laurOpp D).symm (w i))
  have hw : reverseLaur (replicateCol Unit v) = replicateRow Unit w := by
    refine Matrix.ext fun _ i => ?_
    change laurOpp D (op (unop ((laurOpp D).symm (w i)))) = w i
    rw [op_unop, RingEquiv.apply_symm_apply]
  have h := reverseLaur_mul F (replicateCol Unit v)
  rw [hw] at h
  exact (congrArg (fun R : Matrix Unit m (Laur Dᵐᵒᵖ) => R () j) h).symm

/-- The row order criterion becomes the column order criterion in the opposite ring. -/
theorem rowOrderDominates.reverseLaur {F : Matrix m n (Laur D)} {Z : Matrix q n (Laur D)}
    (h : rowOrderDominates F Z) : columnOrderDominates (reverseLaur F) (reverseLaur Z) := by
  intro w i a ha
  simp only [vecMul_reverseLaur, ordL_laurOpp] at ha ⊢
  exact h _ i a ha

end Dual

section Copies

variable {D : Type} {α q p : Type*} [DivisionRing D] [Fintype α] [DecidableEq α] {m n : ℕ}

/-- The integral right witness is obtained by inserting the minor coordinates in each
evaluation copy. -/
theorem exists_integral_copy_right_witness (Q : Matrix (Fin m) (Fin n) (Laur D))
    (Z : Matrix (Fin m × α) q (Laur D))
    (hDom : ∀ a : α, columnOrderDominates Q (Z.submatrix (fun i => (i, a)) id)) :
    ∃ X : Matrix (Fin n × α) q (Laur D), IsIntMat X ∧ copyDiag Q * X = Z := by
  classical
  choose X hX hQ using fun a => exists_integral_right_witness Q
    (Z.submatrix (fun i => (i, a)) id) (hDom a)
  refine ⟨Matrix.of fun i j => X i.2 i.1 j, fun i j => hX i.2 i.1 j, ?_⟩
  refine Matrix.ext fun ⟨i, a⟩ j => ?_
  have h := congrArg (fun R : Matrix (Fin m) q (Laur D) => R i j) (hQ a)
  simpa [Matrix.mul_apply, copyDiag, ite_mul, Fintype.sum_prod_type] using h

omit [Fintype α] in
private theorem reverseLaur_copyDiag (F : Matrix (Fin n) (Fin m) (Laur D)) :
    reverseLaur (copyDiag (α := α) F) = copyDiag (reverseLaur F) := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  change laurOpp D (op (if b = a then F j i else 0)) =
    if a = b then laurOpp D (op (F j i)) else 0
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, op_zero, map_zero]

/-- The dual integral copy witness follows by applying the same selected-minor
construction over the opposite coefficients. -/
theorem exists_integral_copy_left_witness (F : Matrix (Fin n) (Fin m) (Laur D))
    (Z : Matrix p (Fin m × α) (Laur D))
    (hDom : ∀ a : α, rowOrderDominates F (Z.submatrix id (fun i => (i, a)))) :
    ∃ Y : Matrix p (Fin n × α) (Laur D), IsIntMat Y ∧ Y * copyDiag F = Z := by
  have hOpp : ∀ a : α, columnOrderDominates (reverseLaur F)
      ((reverseLaur Z).submatrix (fun i => (i, a)) id) :=
    fun a => (hDom a).reverseLaur
  obtain ⟨Y, hY, h⟩ := exists_integral_copy_right_witness (reverseLaur F) (reverseLaur Z) hOpp
  refine ⟨unreverseLaur Y, (reverseLaur_int _).mp ?_, ?_⟩
  · rwa [reverseLaur_unreverseLaur]
  · apply reverseLaur_injective
    rw [reverseLaur_mul, reverseLaur_unreverseLaur, reverseLaur_copyDiag, h]

/-- With the functional order comparisons at each target copy, the congruence can be
solved integrally and every computed solution returns the desired coefficient window. -/
theorem copy_bit_congruence_spec (N b : ℕ)
    (A : (Matrix (Fin m × α) (Fin m × α) (Laur D))ˣ)
    (F : Matrix (Fin n) (Fin m) (Laur D)) (Q : Matrix (Fin m) (Fin n) (Laur D))
    (U : Matrix p (Fin m × α) (Laur D)) (V : Matrix (Fin m × α) q (Laur D))
    (hColumn : ∀ a : α, columnOrderDominates Q
      ((piScale b ((A⁻¹).val * V)).submatrix (fun i => (i, a)) id))
    (hRow : ∀ a : α, rowOrderDominates F
      ((piScale b (U * (A⁻¹).val)).submatrix id (fun i => (i, a))))
    (hB : IsIntMat (copyDiag F * A.val * copyDiag Q)) :
    (∃ X : Matrix ((Fin n × α) × Fin N) q D,
      truncMat N (copyDiag F * A.val * copyDiag Q) * X =
        truncColumns N (piScale b (copyDiag F * V))) ∧
      ∀ X : Matrix ((Fin n × α) × Fin N) q D,
        truncMat N (copyDiag F * A.val * copyDiag Q) * X =
          truncColumns N (piScale b (copyDiag F * V)) →
        truncMat N (piScale b (U * copyDiag Q)) * X =
          truncColumns N (piScale (2 * (b : ℤ)) (U * (A⁻¹).val * V)) := by
  obtain ⟨X, hXi, hX⟩ := exists_integral_copy_right_witness Q _ hColumn
  obtain ⟨Y, hYi, hY⟩ := exists_integral_copy_left_witness F _ hRow
  exact bit_congruence_spec N b A (copyDiag F) (copyDiag Q) U V X Y hX hY hB hXi hYi

end Copies

end Counting.FixedJoin
