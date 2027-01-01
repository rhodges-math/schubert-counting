module

public import SchubertCounting.Paper.CountingFoldedWrapped
public import SchubertCounting.Paper.CountingFoldedTensorBlocks

/-! # The cyclic action on the full tensor pencil -/

@[expose] public section

namespace Counting

open Matrix

variable {K L R : Type*} [Field K] [Field L] [Algebra K L] [Semiring R]
variable {a l m : ℕ}

/-- Tensor the coefficient matrices with fixed cyclic diagonals at the specified wrap. -/
def foldedWrapPencil (σ : L ≃ₐ[K] L) (c : Fin l → Fin (m + 1) → L)
    (φ : L →+* R) (A : Fin l → Matrix (Fin a) (Fin a) R) (z : R) :
    Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) R :=
  flatMat (foldedBlocks A fun i => foldedWrapped σ (c i) φ z)

/-- The tensor pencil is affine in the central wrap. -/
theorem foldedWrapPencil_affine (σ : L ≃ₐ[K] L) (c : Fin l → Fin (m + 1) → L)
    (φ : L →+* R) (A : Fin l → Matrix (Fin a) (Fin a) R) (z : R)
    (hz : ∀ x, Commute z x) :
    foldedWrapPencil σ c φ A z =
      flatMat (foldedBlocks A fun i => (cycVlow σ (c i)).map φ) +
      z • flatMat (foldedBlocks A fun i => (cycVup σ (c i)).map φ) := by
  have hY := funext fun i => foldedWrapped_affine σ (c i) φ z hz
  rw [foldedWrapPencil, hY]
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  simp only [flatMat, foldedBlocks, Matrix.of_apply, Matrix.sum_apply, Matrix.scalar_apply,
    Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  rw [← mul_assoc, ← (hz _).eq, mul_assoc]

/-- The copy-index cyclic shift conjugates the whole tensor pencil under Frobenius. -/
theorem foldedWrapPencil_covariance (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1)
    (c : Fin l → Fin (m + 1) → L) (φ : L →+* R)
    (A : Fin l → Matrix (Fin a) (Fin a) R) (ρ : R →+* R)
    (hφ : ∀ x, ρ (φ x) = φ (σ x)) (hA : ∀ f p q, ρ (A f p q) = A f p q)
    (z : R) (hz : ∀ x, Commute (ρ z) x) :
    foldedWrapPencil σ c φ A (ρ z) * foldedRepeatHom (foldedShift (ρ z)) =
      foldedRepeatHom (foldedShift (ρ z)) * (foldedWrapPencil σ c φ A z).map ρ := by
  have hCentral (i j : Fin (m + 1)) (x : R) : Commute (foldedShift (ρ z) i j) x := by
    unfold foldedShift
    split_ifs
    · exact hz _
    · exact Commute.one_left _
    · exact Commute.zero_left _
  have he : (fun f => (A f).map ρ) = A := funext fun f => Matrix.ext (hA f)
  simp only [foldedWrapPencil]
  rw [foldedBlocks_mul_right, foldedBlocks_map, he, foldedBlocks_mul_left _ _ _ hCentral]
  exact congrArg (fun Y => flatMat (foldedBlocks A Y))
    (funext fun f => foldedWrapped_covariance σ hσ (c f) φ ρ hφ z hz)

end Counting
