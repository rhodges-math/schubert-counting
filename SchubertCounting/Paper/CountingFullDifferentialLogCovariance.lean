module

public import SchubertCounting.Paper.CountingFullDifferentialLogGlobal

/-! # Triangular covariance of the logarithmic pivots -/

@[expose] public section

namespace Counting

open Matrix FullDifferential

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- The valuation vector of the diagonal of a matrix. -/
def matrixDiagonalLogPivots (D : Derivation k K V) (A : U) :
    Fin (m + 1) → V := fun i => logDerivative D (A.val i i)

/-- Lower triangular multiplication adds the values of its diagonal in row coordinates. -/
theorem matrixLogPivots_mul_lower (D : Derivation k K V)
    {A B : U} (hB : ∀ i j, i < j → B.val i j = 0) (hd : ∀ i, B.val i i ≠ 0) :
    matrixLogPivots D (B * A) = matrixLogPivots D A + matrixDiagonalLogPivots D B := by
  let F := Classical.choice (exists_lowerBruhatForm A)
  let P := permMatrixUnit K (m + 1) F.perm
  let d := fun i => B.val i i
  let B_d := upperDiagonalUnit d hd
  have hD : IsDiagUnit B_d.val := by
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
  let L := C * B_d⁻¹
  have hL : IsLowerUni L.val := by
    change IsLowerUni (C.val * diagonal (fun i => (d i)⁻¹))
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · rw [Matrix.mul_diagonal, hCl i j h, zero_mul]
    · rw [Matrix.mul_diagonal, hCd, mul_inv_cancel₀ (hd i)]
  let E := rowOrderFactor F.perm B_d
  have hE : IsDiagUnit E.val := isDiagUnit_rowOrderFactor F.perm hD
  have he : B * A = L * P * (E * F.upper) := calc
    _ = B * (F.lower * P * F.upper) := congrArg (B * ·) F.factor_eq
    _ = _ := by
      change B * (F.lower * P * F.upper) =
        (B * F.lower * B_d⁻¹) * P * ((P⁻¹ * B_d * P) * F.upper)
      group
  let G : LowerBruhatForm (B * A) :=
    ⟨L, F.perm, E * F.upper, hL, hE.inUpperBorel.mul F.upperBorel, he⟩
  rw [matrixLogPivots_eq D G, matrixLogPivots_eq D F]
  funext i
  let j := F.perm.symm i
  have he' : E.val j j = B.val i i := by
    change (rowOrderFactor F.perm B_d).val j j = _
    rw [rowOrderFactor_diagonal, show F.perm j = i from Equiv.apply_symm_apply F.perm i]
    exact diagonal_apply_eq _ _
  change logDerivative D ((E.val * F.upper.val) j j) =
    logDerivative D (F.upper.val j j) + logDerivative D (B.val i i)
  rw [IsUpper.mul_apply_self hE.inUpperBorel.1 F.upperBorel.1, he',
    logDerivative_mul D (hd i) (F.upperBorel.2 j).ne_zero, add_comm]

/-- The pivot values of a permutation times an upper triangular matrix do not depend
on the processing order. -/
theorem orderedLogPivots_perm_upper (D : Derivation k K V)
    (σ ρ : Equiv.Perm (Fin (m + 1))) {B : U} (hB : InUpperBorel B.val) :
    orderedLogPivots D (permMatrixUnit K (m + 1) σ * B) ρ =
      matrixDiagonalLogPivots D B ∘ σ.symm := by
  let P := permMatrixUnit K (m + 1)
  let F : LowerBruhatForm ((P ρ)⁻¹ * (P σ * B)) :=
    ⟨1, ρ⁻¹ * σ, B, isLowerUni_one, hB, by rw [one_mul, map_mul, map_inv, mul_assoc]⟩
  unfold orderedLogPivots
  rw [matrixLogPivots_eq D F]
  funext i
  change logDerivative D (B.val ((ρ⁻¹ * σ).symm (ρ.symm i)) ((ρ⁻¹ * σ).symm (ρ.symm i))) = _
  change logDerivative D (B.val (σ.symm (ρ (ρ.symm i))) (σ.symm (ρ (ρ.symm i)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Reverse row order converts upper multiplication to lower multiplication and still
records the diagonal correction in the original row labels. -/
theorem orderedLogPivots_reverse_mul_upper (D : Derivation k K V)
    {A B : U} (hB : InUpperBorel B.val) :
    orderedLogPivots D (B * A) Fin.revPerm =
      orderedLogPivots D A Fin.revPerm + matrixDiagonalLogPivots D B := by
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
  change matrixLogPivots D (P⁻¹ * (B * A)) i.rev =
    matrixLogPivots D (P⁻¹ * A) i.rev + logDerivative D (B.val i i)
  rw [he, matrixLogPivots_mul_lower D hC hCd, Pi.add_apply, matrixDiagonalLogPivots, hentry,
    Fin.rev_rev]

/-- Right upper unitriangular multiplication preserves the intrinsic logarithmic pivots. -/
theorem matrixLogPivots_mul_upperUni (D : Derivation k K V)
    {A R : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hR : IsUpperUni R.val) :
    matrixLogPivots D (A * R) = matrixLogPivots D A := by
  let F := Classical.choice (exists_lowerBruhatForm A)
  let G : LowerBruhatForm (A * R) :=
    ⟨F.lower, F.perm, F.upper * R, F.lowerUni, F.upperBorel.mul hR.inUpperBorel,
      by simpa only [mul_assoc] using congrArg (· * R) F.factor_eq⟩
  rw [matrixLogPivots_eq D G, matrixLogPivots_eq D F]
  funext j
  simp only [G, LowerBruhatForm.logPivots, Units.val_mul,
    IsUpper.mul_apply_self F.upperBorel.1 hR.1, hR.2, mul_one]
/-- Right upper unitriangular multiplication preserves every edge of the exchange tensor. -/
theorem matrixLogExchangeTensor_mul_upperUni (D : Derivation k K V)
    {A R : U} (hR : IsUpperUni R.val) :
    matrixLogExchangeTensor D (A * R) = matrixLogExchangeTensor D A := by
  have hp (ρ) : orderedLogPivots D (A * R) ρ = orderedLogPivots D A ρ := by
    rw [orderedLogPivots, orderedLogPivots, ← mul_assoc, matrixLogPivots_mul_upperUni D hR]
  unfold matrixLogExchangeTensor
  simp only [hp]

/-- The exchange tensor vanishes on a permutation times an upper triangular matrix. -/
theorem matrixLogExchangeTensor_perm_upper (D : Derivation k K V)
    (σ : Equiv.Perm (Fin (m + 1))) {B : U} (hB : InUpperBorel B.val) :
    matrixLogExchangeTensor D (permMatrixUnit K (m + 1) σ * B) = 0 := by
  unfold matrixLogExchangeTensor
  simp [orderedLogPivots_perm_upper D σ _ hB]

end Counting
