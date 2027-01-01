module

public import SchubertCounting.Paper.CountingFixedJoinConstant
public import SchubertCounting.Paper.CountingDigitsReturn

/-! # Assembly of the updated pencil from the contracted coefficients -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

section Evaluation

variable {K E ι α m n p q : Type*}
  [Field K] [DivisionRing E] [Algebra K E] [Fintype ι] [Fintype α] [DecidableEq α]

/-- Repeat a rectangular coefficient matrix on every copy. -/
def copyDiag (A : Matrix m n E) : Matrix (m × α) (n × α) E :=
  Matrix.of fun i j => if i.2 = j.2 then A i.1 j.1 else 0

/-- Evaluate a rectangular coefficient family at central copy matrices. -/
def rectTensor (C : ι → Matrix m n E) (X : ι → Matrix α α K) :
    Matrix (m × α) (n × α) E :=
  Matrix.of fun i j => ∑ k, C k i.1 j.1 * algebraMap K E (X k i.2 j.2)

omit [Fintype ι] in
private theorem copyDiag_mul_rectTensor_single [Fintype m]
    (F : Matrix p m E) (C : Matrix m n E) (X : Matrix α α K) :
    copyDiag F * rectTensor (fun _ : Unit => C) (fun _ => X) =
      rectTensor (fun _ : Unit => F * C) (fun _ => X) := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  simp [Matrix.mul_apply, rectTensor, copyDiag, Fintype.sum_prod_type, ite_mul,
    Finset.sum_mul, mul_assoc]

omit [Fintype ι] in
private theorem rectTensor_single_mul_copyDiag [Fintype n]
    (C : Matrix m n E) (Q : Matrix n q E) (X : Matrix α α K) :
    rectTensor (fun _ : Unit => C) (fun _ => X) * copyDiag Q =
      rectTensor (fun _ : Unit => C * Q) (fun _ => X) := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  simp only [Matrix.mul_apply, rectTensor, copyDiag, Fintype.sum_prod_type, Matrix.of_apply,
    Fintype.sum_unique, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Algebra.commutes, ← mul_assoc]

omit [Fintype α] [DecidableEq α] in
private theorem rectTensor_sum (C : ι → Matrix m n E) (X : ι → Matrix α α K) :
    rectTensor C X = ∑ k, rectTensor (fun _ : Unit => C k) (fun _ => X k) := by
  refine Matrix.ext fun i j => ?_
  simp [rectTensor, Matrix.sum_apply]

/-- Contraction by constant matrices commutes with substituting central copy matrices. -/
theorem copyDiag_mul_rectTensor_mul_copyDiag [Fintype m] [Fintype n]
    (F : Matrix p m E) (C : ι → Matrix m n E) (Q : Matrix n q E)
    (X : ι → Matrix α α K) :
    copyDiag F * rectTensor C X * copyDiag Q = rectTensor (fun k => F * C k * Q) X := by
  rw [rectTensor_sum C X, rectTensor_sum (fun k => F * C k * Q) X]
  simp only [Matrix.mul_sum, Matrix.sum_mul, copyDiag_mul_rectTensor_single,
    rectTensor_single_mul_copyDiag]

end Evaluation

section Scale

variable {D : Type} {ι β m n p q : Type*}
  [DivisionRing D] [Fintype ι] [Fintype β] [DecidableEq β] [Fintype m] [Fintype n]

private theorem contracted_piScale (a : ℤ) (F : Matrix p m (Laur D))
    (C : Matrix m n (Laur D)) (Q : Matrix n q (Laur D)) :
    F * piScale a C * Q = piScale a (F * C * Q) := by
  have h₁ : F * piScale a C = piScale a (F * C) := by
    refine Matrix.ext fun i j => ?_
    simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← piPow_comm a (F i k), mul_assoc]
  rw [h₁]
  refine Matrix.ext fun i j => ?_
  change (∑ k, (piPow a * (F * C) i k) * Q k j) =
    piPow a * ∑ k, (F * C) i k * Q k j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

variable {K : Type*} [Field K] [Algebra K (Laur D)]

/-- The updated contraction is assembled by scaling the previously read contracted
coefficients and substituting at the target copy matrices. -/
theorem copyDiag_bit_contract (bit : ι → Bool) (F : Matrix p m (Laur D))
    (C : ι → Matrix m n (Laur D)) (Q : Matrix n q (Laur D))
    (X : ι → Matrix β β K) :
    copyDiag F * rectTensor (fun k => piScale ((bit k).toNat) (C k)) X * copyDiag Q =
      rectTensor (fun k => piScale ((bit k).toNat) (F * C k * Q)) X := by
  rw [copyDiag_mul_rectTensor_mul_copyDiag]
  congr 1
  funext k
  exact contracted_piScale _ F (C k) Q

end Scale

section Integral

variable {D : Type} {K ι α β : Type*} [DivisionRing D] [Field K] [Algebra K (Laur D)]
  [Fintype α] [DecidableEq α]

/-- The contracted coefficients are integral if the stored tables are integral. -/
theorem contractedCoeffs_integral (base : Matrix α α (Laur D))
    (letters : ι → Matrix α α (Laur D)) (sim : Matrix α α (Laur D)) (e : α)
    (hBase : IsIntMat base) (hLetters : ∀ k, IsIntMat (letters k)) (hSim : IsIntMat sim)
    (k : Option ι) :
    IsIntMat (contractedCoeffs base letters sim e k) := by
  cases k with
  | none =>
    have hMask : IsIntMat (Matrix.single e e (1 : Laur D)) := by
      intro i j
      rw [Matrix.single_apply]
      split_ifs
      · exact isIntL_one
      · exact isIntL_zero
    have hProd := isIntMat_mul hMask hBase
    exact fun i j => isIntL_add (hSim i j) (hProd i j)
  | some k => exact fun i j => isIntL_neg (hLetters k i j)

omit [Fintype α] [DecidableEq α] in
/-- Assembly from integral contracted coefficients stays integral when the central
substitutions are integral. -/
theorem rectTensor_bit_integral [Fintype ι]
    (bit : ι → Bool) (C : ι → Matrix α α (Laur D)) (X : ι → Matrix β β K)
    (hC : ∀ k, IsIntMat (C k)) (hX : ∀ k a b, IsIntL (algebraMap K (Laur D) (X k a b))) :
    IsIntMat (rectTensor (fun k => piScale ((bit k).toNat) (C k)) X) := by
  intro i j
  apply isIntL_sum
  intro k _
  exact isIntL_mul (isIntL_mul (isIntL_piPow (Int.natCast_nonneg _)) (hC k i.1 j.1))
    (hX k i.2 j.2)

end Integral

end Counting.FixedJoin
