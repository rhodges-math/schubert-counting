module

public import SchubertCounting.Paper.CountingFixedJoinWitnessSplit

/-! # Composition and difference of affine Laurent outputs -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Block

variable {R m n p q : Type*} [Ring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A constant coupling joins two full solves in a block triangular square. -/
def affineCascadeUnit (J : (Matrix m m R)ˣ) (A : (Matrix n n R)ˣ) (B : Matrix m n R) :
    (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := fromBlocks J.val (-B) 0 A.val
  inv := fromBlocks (J⁻¹).val ((J⁻¹).val * B * (A⁻¹).val) 0 (A⁻¹).val
  val_inv := by
    have h : J.val * ((J⁻¹).val * B * (A⁻¹).val) = B * (A⁻¹).val := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, J.mul_inv, Matrix.one_mul]
    rw [Matrix.fromBlocks_multiply]
    simp [h]
  inv_val := by
    have h : (J⁻¹).val * B * (A⁻¹).val * A.val = (J⁻¹).val * B := by
      rw [Matrix.mul_assoc ((J⁻¹).val * B), A.inv_mul, Matrix.mul_one]
    rw [Matrix.fromBlocks_multiply]
    simp [h]

/-- The upper-right output of a cascade is a composition of the two inverse solves. -/
theorem affineCascade_output (J : (Matrix m m R)ˣ) (A : (Matrix n n R)ˣ)
    (B : Matrix m n R) (U : Matrix p m R) (V : Matrix n q R) :
    fromCols U 0 * ((affineCascadeUnit J A B)⁻¹).val * fromRows 0 V =
      U * (J⁻¹).val * B * (A⁻¹).val * V := by
  change fromCols U 0 * fromBlocks (J⁻¹).val ((J⁻¹).val * B * (A⁻¹).val) 0 (A⁻¹).val *
    fromRows 0 V = _
  rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]

/-- Two diagonal solves with opposite output maps give the difference of the outputs. -/
theorem affineCascade_difference (J : (Matrix m m R)ˣ) (A : (Matrix n n R)ˣ)
    (U : Matrix p m R) (V : Matrix m q R) (U' : Matrix p n R) (V' : Matrix n q R) :
    fromCols U (-U') * ((affineCascadeUnit J A 0)⁻¹).val * fromRows V V' =
      U * (J⁻¹).val * V - U' * (A⁻¹).val * V' := by
  change fromCols U (-U') * fromBlocks (J⁻¹).val ((J⁻¹).val * 0 * (A⁻¹).val) 0 (A⁻¹).val *
    fromRows V V' = _
  rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

end Block

section Affine

variable {E D S ι m n : Type*} [DivisionRing E] [DivisionRing D] [DivisionRing S]
  [Fintype ι] {h : ℕ}

/-- The coupling in the cascade is constant in the passive variables. -/
def affineCascadeCoeffs (C : Option ι → Matrix m m E) (D₀ : Option ι → Matrix n n E)
    (B : Matrix m n E) : Option ι → Matrix (m ⊕ n) (m ⊕ n) E :=
  fun l => fromBlocks (C l) (l.elim (-B) (fun _ => 0)) 0 (D₀ l)

/-- A division-ring evaluation respects the two affine pencils and their constant coupling. -/
theorem evalDivisionPencil_affineCascadeCoeffs (φ : E →+* D) (Y : ι → D)
    (C : Option ι → Matrix m m E) (D₀ : Option ι → Matrix n n E) (B : Matrix m n E) :
    evalDivisionPencil φ (affineCascadeCoeffs C D₀ B) Y =
      fromBlocks (evalDivisionPencil φ C Y) (-(B.map φ)) 0 (evalDivisionPencil φ D₀ Y) := by
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [affineCascadeCoeffs, evalDivisionPencil]

/-- Tensor evaluation repeats the coupling and groups the two affine state spaces. -/
theorem letterTensorLaur_affineCascadeCoeffs (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : Y none = 1)
    (C : Option ι → Matrix m m (Laur E)) (D₀ : Option ι → Matrix n n (Laur E))
    (B : Matrix m n (Laur E)) :
    (letterTensorLaur φ (affineCascadeCoeffs C D₀ B) Y).submatrix
      (Equiv.sumProdDistrib m n (Fin h)).symm (Equiv.sumProdDistrib m n (Fin h)).symm =
      fromBlocks (letterTensorLaur φ C Y) (-(rankKronR (B.map (mapL φ)))) 0
        (letterTensorLaur φ D₀ Y) := by
  refine Matrix.ext fun i j => ?_
  rcases i with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases j with ⟨j, b⟩ | ⟨j, b⟩
  all_goals
    simp [affineCascadeCoeffs, letterTensorLaur, divisionPencilTensor, rankKronR,
        Fintype.sum_option, hY,
      Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

end Affine

end Counting.FixedJoin
