module

public import SchubertCounting.Paper.CountingLetterRankTwoGroup
public import SchubertCounting.Paper.CountingIncidencePencil
public import Mathlib.Data.Matrix.Composition

/-! # The two-group tensor as a matrix-valued substitution

The first group acts on the last tensor index and the second group acts on the
middle one. Flattening the matrix-valued evaluation gives the rank theorem's
tensor pencil, up to association of the tensor indices.
-/

@[expose] public section

namespace Counting.OrderPrice

open Matrix SkewFields

variable {k ι κ m n : Type*} [Field k] [Fintype ι] [Fintype κ] {a b : ℕ}

/-- Matrix-valued letters for a two-group substitution. -/
noncomputable def tensorLetters (X : ι → Matrix (Fin a) (Fin a) k)
    (Y : κ → Matrix (Fin b) (Fin b) k) :
    ι ⊕ κ → Matrix (Fin b × Fin a) (Fin b × Fin a) (Laur k)
  | .inl i => fun p q => MNSeries.C ((1 : Matrix (Fin b) (Fin b) k) p.1 q.1) *
      MNSeries.C (X i p.2 q.2)
  | .inr j => fun p q => MNSeries.C (Y j p.1 q.1) *
      MNSeries.C ((1 : Matrix (Fin a) (Fin a) k) p.2 q.2)

private theorem scalar_apply_prod (c : Laur k) (p q : Fin b × Fin a) :
    scalar (Fin b × Fin a) c p q =
      c * (MNSeries.C ((1 : Matrix (Fin b) (Fin b) k) p.1 q.1) *
        MNSeries.C ((1 : Matrix (Fin a) (Fin a) k) p.2 q.2)) := by
  rw [Matrix.scalar_apply]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;>
    simp [Matrix.diagonal, Matrix.one_apply, Prod.ext_iff, h₁, h₂]

private theorem mapL_id' (u : Laur k) : mapL (RingHom.id k) u = u :=
  laur_ext fun _ => rfl

private theorem evalOverRing_scalar_apply {γ : Type*} [Fintype γ] [DecidableEq γ]
    (C : Option (ι ⊕ κ) → Matrix m n (Laur k))
    (X : ι ⊕ κ → Matrix γ γ (Laur k)) (p : m) (q : n) (b c : γ) :
    Incidence.evalOverRing (scalar γ) C X p q b c =
      scalar γ (C none p q) b c + ∑ l, C (some l) p q * X l b c := by
  simp only [Incidence.evalOverRing, Matrix.add_apply, Matrix.sum_apply]
  refine congrArg (scalar γ (C none p q) b c + ·) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Flattening the matrix-valued substitution yields the rank theorem's tensor pencil. -/
theorem twoGroupTensor_eq_comp (C : Option (ι ⊕ κ) → Matrix m n (Laur k))
    (X : ι → Matrix (Fin a) (Fin a) k) (Y : κ → Matrix (Fin b) (Fin b) k) :
    twoGroupTensorLaur C X Y =
      (Matrix.comp _ _ _ _ _ (Incidence.evalOverRing (scalar (Fin b × Fin a)) C
        (tensorLetters X Y))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  refine Matrix.ext fun p q => ?_
  simp only [twoGroupTensorLaur, letterTensorLaur, divisionPencilTensor, firstGroupCoeffsAt,
    Matrix.map_apply, Fintype.sum_option, Fintype.sum_sum_type, optLetter, Option.elim,
    Option.map_none, Option.map_some, mapL_id', Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.comp_apply, evalOverRing_scalar_apply, scalar_apply_prod, tensorLetters]
  rw [add_mul, Finset.sum_mul]
  simp only [mul_assoc]
  abel

end Counting.OrderPrice
