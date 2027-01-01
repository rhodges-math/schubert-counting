module

public import SchubertCounting.Paper.CountingSpanTriLift

/-! # Diagonal lifts and inverse translations -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- A diagonal unit has the matrix of its diagonal entries. -/
theorem diagUnit_eq_diagonal {D : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) :
    D.val = diagonal (fun i => D.val i i) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h, hD.1 _ _ h]

/-- The inverse of a diagonal unit is obtained by inverting its entries. -/
theorem diagUnit_inv_eq_diagonal {D : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) :
    D.inv = diagonal (fun i => (D.val i i)⁻¹) := by
  have h : D = upperDiagonalUnit (fun i => D.val i i) (fun i => (hD.2 i).ne_zero) :=
    Units.ext (diagUnit_eq_diagonal hD)
  have he := congrArg Units.inv h
  simpa only [upperDiagonalUnit] using he

/-- The inverse of a diagonal unit again has nonzero diagonal entries. -/
theorem isDiagUnit_inv {D : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) :
    IsDiagUnit D.inv := by
  rw [diagUnit_inv_eq_diagonal hD]
  refine ⟨fun _ _ h => diagonal_apply_ne _ h, fun i => ?_⟩
  exact isUnit_iff_ne_zero.mpr (by simp [(hD.2 i).ne_zero])

/-- Reading a diagonal unit in a permutation order only reindexes its diagonal. -/
theorem isDiagUnit_rowOrderFactor {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {D : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hD : IsDiagUnit D.val) :
    IsDiagUnit (rowOrderFactor σ D).val := by
  change IsDiagUnit (permBlock σ⁻¹ * D.val * permBlock σ)
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    change D.val (σ i) (σ j) = 0
    exact hD.1 _ _ fun e => h (σ.injective e)
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hD.2 (σ i)

section Translations

variable {G T : Type*} [Group G] [AddCommGroup T]

/-- Translation by zero is the identity. -/
theorem rowTensorTranslation_zero : rowTensorTranslation (G := G) (0 : T) = 1 := by
  ext p : 1
  change (1 * p.1, p.2 + (0 : T)) = p
  simp

/-- Composing translations adds their parameters. -/
theorem rowTensorTranslation_add (u v : T) :
    rowTensorTranslation (G := G) u * rowTensorTranslation v = rowTensorTranslation (u + v) := by
  ext p : 1
  change (1 * (1 * p.1), p.2 + v + u) = (1 * p.1, p.2 + (u + v))
  simp only [one_mul]
  congr 1
  abel

end Translations

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V]

/-- The identity matrix has the identity upper lift. -/
theorem rowUpperLift_one (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) :
    rowUpperLift ν ψ (1 : (Matrix (Fin n) (Fin n) K)ˣ) = 1 := by
  have hu : IsUpperUni (1 : Matrix (Fin n) (Fin n) K) :=
    ⟨inUpperBorel_one.1, Matrix.one_apply_eq⟩
  ext p : 1
  change (1 * p.1, p.2 + rowUpperDelta ν ψ 1 p.1.val) = p
  simp [rowUpperDelta_upperUni ν ψ hu]

/-- The diagonal pairing with the inverse is minus the diagonal self pairing. -/
theorem rowDiagTensor_diag_inv (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {D : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) :
    rowDiagTensor ν ψ D.val D.inv = -rowDiagTensor ν ψ D.val D.val := by
  simp only [rowDiagTensor, diagUnit_inv_eq_diagonal hD, diagonal_apply_eq,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val0_inv ν (hD.2 i).ne_zero, map_neg, TensorProduct.tmul_neg]

/-- The inverse of the diagonal lift differs from the lift of the inverse by translation. -/
theorem rowUpperLift_diag_inv (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {D : (Matrix (Fin n) (Fin n) K)ˣ} (hD : IsDiagUnit D.val) :
    (rowUpperLift ν ψ D)⁻¹ =
      rowTensorTranslation (rowDiagTensor ν ψ D.val D.val) * rowUpperLift ν ψ D⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  have hcomm := (rowUpperLift_commute_translation ν ψ D (rowDiagTensor ν ψ D.val D.val)).eq
  have hprod :=
    rowUpperLift_mul ν ψ (B := D) (C := D⁻¹) hD.inUpperBorel (isDiagUnit_inv hD).inUpperBorel
  have hpair : rowDiagTensor ν ψ D.val (D⁻¹).val = -rowDiagTensor ν ψ D.val D.val :=
    rowDiagTensor_diag_inv ν ψ hD
  rw [mul_inv_cancel, rowUpperLift_one, mul_one, hpair] at hprod
  rw [← mul_assoc, hcomm, mul_assoc, hprod, rowTensorTranslation_add, add_neg_cancel,
    rowTensorTranslation_zero]

end Counting
