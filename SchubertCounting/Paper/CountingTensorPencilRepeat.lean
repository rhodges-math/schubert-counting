module

public import SchubertCounting.Paper.CountingTensorPencilFull

/-! # Repeating tensor factors

Repeating each factor by an identity produces an ordinary direct sum after a
permutation of indices. Thus one full tensor point yields full generic points
at every componentwise multiple of its two sizes.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields
open scoped Kronecker

noncomputable section

variable {k R ι κ n : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n] {a b u v : ℕ}

/-- Repeat a scalar matrix by a parallel identity factor. -/
def tensorRepeat (u : ℕ) (X : Matrix (Fin a) (Fin a) R) :
    Matrix (Fin (a * u)) (Fin (a * u)) R :=
  reindex finProdFinEquiv finProdFinEquiv (X ⊗ₖ (1 : Matrix (Fin u) (Fin u) R))

private theorem tensorRepeat_apply (X : Matrix (Fin a) (Fin a) R) (p q : Fin a × Fin u) :
    tensorRepeat u X (finProdFinEquiv p) (finProdFinEquiv q) =
      X p.1 q.1 * (1 : Matrix (Fin u) (Fin u) R) p.2 q.2 := by
  let e : Fin a × Fin u ≃ Fin (a * u) := finProdFinEquiv
  change (X ⊗ₖ (1 : Matrix (Fin u) (Fin u) R)) (e.symm (e p)) (e.symm (e q)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private def tensorRepeatEquiv (n : Type*) (a b u v : ℕ) :
    (((n × Fin b) × Fin a) × (Fin v × Fin u)) ≃ ((n × Fin (b * v)) × Fin (a * u)) where
  toFun x := ((x.1.1.1, finProdFinEquiv (x.1.1.2, x.2.1)), finProdFinEquiv (x.1.2, x.2.2))
  invFun x :=
    let q : Fin b × Fin v := finProdFinEquiv.symm x.1.2
    let p : Fin a × Fin u := finProdFinEquiv.symm x.2
    (((x.1.1, q.1), p.1), q.2, p.2)
  left_inv := by rintro ⟨⟨⟨i, q⟩, p⟩, q', p'⟩; simp
  right_inv := by
    rintro ⟨⟨i, q⟩, p⟩
    change ((i, finProdFinEquiv (finProdFinEquiv.symm q)),
      finProdFinEquiv (finProdFinEquiv.symm p)) = ((i, q), p)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [Fintype n] [DecidableEq n] in
private theorem twoGroupTensorOrd_repeat (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) R) (Y : κ → Matrix (Fin b) (Fin b) R) :
    (twoGroupTensorOrd C (fun i => tensorRepeat u (X i)) (fun j => tensorRepeat v (Y j))).submatrix
        (tensorRepeatEquiv n a b u v) (tensorRepeatEquiv n a b u v) =
      twoGroupTensorOrd C X Y ⊗ₖ (1 : Matrix (Fin v × Fin u) (Fin v × Fin u) R) := by
  refine Matrix.ext fun ⟨⟨⟨p, j⟩, i⟩, j', i'⟩ ⟨⟨⟨q, l⟩, k⟩, l', k'⟩ => ?_
  simp only [kroneckerMap_apply, Matrix.submatrix_apply, tensorRepeatEquiv, Equiv.coe_fn_mk,
    twoGroupTensorOrd_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hi : finProdFinEquiv (i, i') = finProdFinEquiv (k, k') ↔ i = k ∧ i' = k' :=
    (Equiv.apply_eq_iff_eq finProdFinEquiv).trans Prod.ext_iff
  have hj : finProdFinEquiv (j, j') = finProdFinEquiv (l, l') ↔ j = l ∧ j' = l' :=
    (Equiv.apply_eq_iff_eq finProdFinEquiv).trans Prod.ext_iff
  cases f with
  | none =>
      by_cases h₁ : i = k <;> by_cases h₂ : j = l <;> by_cases h₃ : i' = k' <;>
        by_cases h₄ : j' = l' <;> simp [optLetter, Matrix.one_apply, Prod.ext_iff,
          hi, hj, h₁, h₂, h₃, h₄]
  | some f =>
      rcases f with t | t
      · by_cases h₁ : j = l <;> by_cases h₂ : i' = k' <;> by_cases h₃ : j' = l' <;>
          simp [optLetter, tensorLetters, tensorRepeat_apply, Matrix.one_apply,
            Prod.ext_iff, hj, h₁, h₂, h₃]
      · by_cases h₁ : i = k <;> by_cases h₂ : i' = k' <;> by_cases h₃ : j' = l' <;>
          simp [optLetter, tensorLetters, tensorRepeat_apply, Matrix.one_apply,
            Prod.ext_iff, hi, h₁, h₂, h₃]

/-- Repeating each factor preserves fullness. -/
theorem isUnit_twoGroupTensorOrd_repeat (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) R) (Y : κ → Matrix (Fin b) (Fin b) R)
    (h : IsUnit (twoGroupTensorOrd C X Y)) :
    IsUnit (twoGroupTensorOrd C (fun i => tensorRepeat u (X i))
      (fun j => tensorRepeat v (Y j))) := by
  let e := tensorRepeatEquiv n a b u v
  let I : Matrix (Fin v × Fin u) (Fin v × Fin u) R := 1
  have hk : IsUnit (twoGroupTensorOrd C X Y ⊗ₖ I) := by
    obtain ⟨A, hA⟩ := h
    rw [← hA]
    refine ⟨⟨(A : Matrix _ _ R) ⊗ₖ I, (↑A⁻¹ : Matrix _ _ R) ⊗ₖ I, ?_, ?_⟩, rfl⟩
    ·
      rw [← mul_kronecker_mul, Units.mul_inv, show I * I = 1 by simp [I], one_kronecker_one]
    · rw [← mul_kronecker_mul, Units.inv_mul, show I * I = 1 by simp [I], one_kronecker_one]
  have hR := (twoGroupTensorOrd_repeat (u := u) (v := v) C X Y).symm ▸ hk
  exact (MulEquiv.isUnit_map (Matrix.reindexRingEquiv R e.symm)).mp hR

variable {k J : Type} [Field k] [Finite k] [Fintype J] [DecidableEq J] {g r : ℕ}

/-- A family of full squares remains full at generic points at every componentwise multiple
of one pair of positive factor sizes. -/
theorem exists_full_twoGroupTensor_multiples {n : J → Type} [∀ j, Fintype (n j)]
    [∀ j, DecidableEq (n j)] (C : (j : J) → Option (Fin g ⊕ Fin r) → Matrix (n j) (n j) k)
    (hC : ∀ j, IsUnit (evalDivisionPencil TwoGroupField.const (C j) TwoGroupField.letter)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ u v : ℕ, ∀ j,
      IsUnit (flatMat (evalPencilR (C j)
        (tensorGenericLetters k (Fin g) (Fin r) (a * u) (b * v)))) := by
  obtain ⟨a, b, X, Y, ha, hb, hZ⟩ := exists_full_twoGroupTensorOrd_family C hC
  exact ⟨a, b, ha, hb, fun u v j => isUnit_tensor_generic (C j) _ _
    (isUnit_twoGroupTensorOrd_repeat (u := u) (v := v) (C j) X Y (hZ j))⟩

end

end Counting
