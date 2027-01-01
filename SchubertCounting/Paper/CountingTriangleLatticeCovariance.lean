module

public import SchubertCounting.Paper.CountingTriangleLatticeGlobal

/-! # Triangular covariance of the intrinsic pivot values -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- The valuation vector of the diagonal of a matrix. -/
def matrixDiagonalValues (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    Fin (m + 1) → V := fun i => ψ (val0 ν (A.val i i))

/-- Lower triangular multiplication adds the values of its diagonal in row coordinates. -/
theorem matrixPivotValues_mul_lower (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A B : U} (hB : ∀ i j, i < j → B.val i j = 0) (hd : ∀ i, B.val i i ≠ 0) :
    matrixPivotValues ν ψ (B * A) = matrixPivotValues ν ψ A + matrixDiagonalValues ν ψ B := by
  let F := Classical.choice (exists_lowerBruhatForm A)
  let P := permMatrixUnit K (m + 1) F.perm
  let d := fun i => B.val i i
  let D := upperDiagonalUnit d hd
  have hD : IsDiagUnit D.val := by
    refine ⟨fun i j h => diagonal_apply_ne _ h, fun i => ?_⟩
    change IsUnit (diagonal d i i)
    rw [diagonal_apply_eq]
    exact (hd i).isUnit
  let C := B * F.lower
  have hBt : IsUpper B.valᵀ := fun i j h => hB j i h
  have hFt : IsUpperUni F.lower.valᵀ :=
    ⟨fun i j h => F.lowerUni.1 j i h, fun i => F.lowerUni.2 i⟩
  have hCl (i j) (h : i < j) : C.val i j = 0 := by
    change (B.val * F.lower.val)ᵀ j i = 0
    rw [Matrix.transpose_mul]
    exact (hFt.1.mul hBt) j i h
  have hCd (i) : C.val i i = d i := by
    change (B.val * F.lower.val)ᵀ i i = _
    rw [Matrix.transpose_mul, IsUpper.mul_apply_self hFt.1 hBt, hFt.2, one_mul]
    rfl
  let L := C * D⁻¹
  have hL : IsLowerUni L.val := by
    change IsLowerUni (C.val * diagonal (fun i => (d i)⁻¹))
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · rw [Matrix.mul_diagonal, hCl i j h, zero_mul]
    · rw [Matrix.mul_diagonal, hCd, mul_inv_cancel₀ (hd i)]
  let E := rowOrderFactor F.perm D
  have hE : IsDiagUnit E.val := isDiagUnit_rowOrderFactor F.perm hD
  have he : B * A = L * P * (E * F.upper) := calc
    _ = B * (F.lower * P * F.upper) := congrArg (B * ·) F.factor_eq
    _ = _ := by
      change B * (F.lower * P * F.upper) =
        (B * F.lower * D⁻¹) * P * ((P⁻¹ * D * P) * F.upper)
      group
  let G : LowerBruhatForm (B * A) :=
    ⟨L, F.perm, E * F.upper, hL, hE.inUpperBorel.mul F.upperBorel, he⟩
  rw [matrixPivotValues_eq ν ψ G, matrixPivotValues_eq ν ψ F]
  funext i
  let j := F.perm.symm i
  have he' : E.val j j = B.val i i := by
    change (rowOrderFactor F.perm D).val j j = _
    rw [rowOrderFactor_diagonal, show F.perm j = i from Equiv.apply_symm_apply F.perm i]
    exact diagonal_apply_eq _ _
  change ψ (val0 ν ((E.val * F.upper.val) j j)) =
    ψ (val0 ν (F.upper.val j j)) + ψ (val0 ν (B.val i i))
  rw [IsUpper.mul_apply_self hE.inUpperBorel.1 F.upperBorel.1, he',
    val0_mul ν (hd i) (F.upperBorel.2 j).ne_zero, map_add, add_comm]

/-- The pivot values of a permutation times an upper triangular matrix do not depend
on the processing order. -/
theorem orderedPivotValues_perm_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ ρ : Equiv.Perm (Fin (m + 1))) {B : U} (hB : InUpperBorel B.val) :
    orderedPivotValues ν ψ (permMatrixUnit K (m + 1) σ * B) ρ =
      matrixDiagonalValues ν ψ B ∘ σ.symm := by
  let P := permMatrixUnit K (m + 1)
  let F : LowerBruhatForm ((P ρ)⁻¹ * (P σ * B)) :=
    ⟨1, ρ⁻¹ * σ, B, isLowerUni_one, hB, by rw [one_mul, map_mul, map_inv, mul_assoc]⟩
  unfold orderedPivotValues
  rw [matrixPivotValues_eq ν ψ F]
  funext i
  change ψ (val0 ν (B.val ((ρ⁻¹ * σ).symm (ρ.symm i)) ((ρ⁻¹ * σ).symm (ρ.symm i)))) = _
  change ψ (val0 ν (B.val (σ.symm (ρ (ρ.symm i))) (σ.symm (ρ (ρ.symm i))))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Reverse row order converts upper multiplication to lower multiplication and still
records the diagonal correction in the original row labels. -/
theorem orderedPivotValues_reverse_mul_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A B : U} (hB : InUpperBorel B.val) :
    orderedPivotValues ν ψ (B * A) Fin.revPerm =
      orderedPivotValues ν ψ A Fin.revPerm + matrixDiagonalValues ν ψ B := by
  let P := permMatrixUnit K (m + 1) Fin.revPerm
  let C := P⁻¹ * B * P
  have hP : P⁻¹ = P := inv_eq_of_mul_eq_one_right (Units.ext permBlock_rev_mul_self)
  have hentry (i j : Fin (m + 1)) : C.val i j = B.val i.rev j.rev := by
    change (P⁻¹ * B * P).val i j = _
    rw [hP]
    change (permBlock Fin.revPerm * B.val * permBlock Fin.revPerm :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j = _
    rw [permBlock_mul_mul_permBlock_apply]
    rfl
  have hC (i j) (h : i < j) : C.val i j = 0 := by
    rw [hentry]
    exact hB.1 _ _ (Fin.rev_lt_rev.mpr h)
  have hCd (i) : C.val i i ≠ 0 := by rw [hentry]; exact (hB.2 _).ne_zero
  have he : P⁻¹ * (B * A) = C * (P⁻¹ * A) := by
    dsimp only [C]
    group
  funext i
  change matrixPivotValues ν ψ (P⁻¹ * (B * A)) i.rev =
    matrixPivotValues ν ψ (P⁻¹ * A) i.rev + ψ (val0 ν (B.val i i))
  rw [he, matrixPivotValues_mul_lower ν ψ hC hCd, Pi.add_apply, matrixDiagonalValues, hentry,
    Fin.rev_rev]

variable [Module ℚ V]

/-- Right upper unitriangular multiplication preserves every edge of the exchange tensor. -/
theorem matrixExchangeTensor_mul_upperUni (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A R : U} (hR : IsUpperUni R.val) :
    matrixExchangeTensor ν ψ (A * R) = matrixExchangeTensor ν ψ A := by
  have hp (ρ) : orderedPivotValues ν ψ (A * R) ρ = orderedPivotValues ν ψ A ρ := by
    rw [orderedPivotValues, orderedPivotValues, ← mul_assoc, matrixPivotValues_mul_upperUni ν ψ hR]
  unfold matrixExchangeTensor
  simp only [hp]

/-- The exchange tensor vanishes on a permutation times an upper triangular matrix. -/
theorem matrixExchangeTensor_perm_upper (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (σ : Equiv.Perm (Fin (m + 1))) {B : U} (hB : InUpperBorel B.val) :
    matrixExchangeTensor ν ψ (permMatrixUnit K (m + 1) σ * B) = 0 := by
  unfold matrixExchangeTensor
  simp [orderedPivotValues_perm_upper ν ψ σ _ hB, pivotStepCost]

end Counting
