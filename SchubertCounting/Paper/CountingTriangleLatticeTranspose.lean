module

public import SchubertCounting.Paper.CountingTriangleLatticeMatrix

/-! # Pivot values of the transpose of a lower Bruhat form -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {K : Type*} [Field K]

/-- Transposition of an invertible matrix, with the transposed inverse. -/
def pivotTranspose (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ where
  val := A.valᵀ
  inv := A.invᵀ
  val_inv := by rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one]

/-- The transpose reverses products. -/
theorem pivotTranspose_mul (A B : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    pivotTranspose (A * B) = pivotTranspose B * pivotTranspose A :=
  Units.ext (Matrix.transpose_mul A.val B.val)

/-- Transposing twice is the identity. -/
@[simp]
theorem pivotTranspose_twice (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    pivotTranspose (pivotTranspose A) = A := Units.ext (Matrix.transpose_transpose A.val)

/-- The transpose of a permutation matrix is its inverse. -/
theorem pivotTranspose_perm (ρ : Equiv.Perm (Fin (m + 1))) :
    pivotTranspose (permMatrixUnit K (m + 1) ρ) = (permMatrixUnit K (m + 1) ρ)⁻¹ := by
  apply Units.ext
  change (permBlock ρ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)ᵀ = permBlock ρ⁻¹
  ext i j
  rw [Matrix.transpose_apply, permBlock_apply, permBlock_apply]
  change (if j = ρ i then (1 : K) else 0) = if i = ρ.symm j then 1 else 0
  have h : j = ρ i ↔ i = ρ.symm j := eq_comm.trans (Equiv.eq_symm_apply ρ).symm
  by_cases he : j = ρ i
  · rw [ite_eq_left he, ite_eq_left (h.mp he)]
  · rw [ite_eq_right he, ite_eq_right (fun h' => he (h.mpr h'))]

namespace LowerBruhatForm

/-- Transposing an upper tail times a permutation times a lower factor gives a lower Bruhat
form with inverse permutation. Its upper tail comes from the original lower factor scaled by
the diagonal entries of the form in pivot order. -/
theorem exists_transposeForm {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (F : LowerBruhatForm (m := m) (K := K) A) :
    ∃ G : LowerBruhatForm (pivotTranspose A), G.perm = F.perm⁻¹ ∧
      ∀ i j, G.upper.val i j =
        F.upper.val (F.perm.symm i) (F.perm.symm i) * F.lower.val j i := by
  let p : Fin (m + 1) → K := fun i => F.upper.val i i
  have hp (i) : p i ≠ 0 := (F.upperBorel.2 i).ne_zero
  let D := upperDiagonalUnit p hp
  have hD : IsDiagUnit D.val := by
    refine ⟨fun i j h => diagonal_apply_ne _ h, fun i => ?_⟩
    change IsUnit (diagonal p i i)
    rw [diagonal_apply_eq]
    exact (hp i).isUnit
  let P := permMatrixUnit K (m + 1) F.perm
  let E := P * D * P⁻¹
  have hE : IsDiagUnit E.val := isDiagUnit_perm_conj F.perm hD
  let M := pivotTranspose F.upper * D⁻¹
  have hM : IsLowerUni M.val := by
    change IsLowerUni (F.upper.valᵀ * diagonal (fun i => (p i)⁻¹))
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · rw [Matrix.mul_diagonal, Matrix.transpose_apply, F.upperBorel.1 _ _ h, zero_mul]
    · rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      exact mul_inv_cancel₀ (hp i)
  let N := pivotTranspose F.lower
  have hN : IsUpperUni N.val :=
    ⟨fun i j h => F.lowerUni.1 j i h, fun i => F.lowerUni.2 i⟩
  have hA : pivotTranspose A = pivotTranspose F.upper * P⁻¹ * N := by
    simpa only [pivotTranspose_mul, pivotTranspose_perm, mul_assoc] using
      congrArg pivotTranspose F.factor_eq
  have he : pivotTranspose A = M * (permMatrixUnit K (m + 1) F.perm⁻¹) * (E * N) := by
    rw [map_inv, hA]
    change pivotTranspose F.upper * P⁻¹ * N =
      (pivotTranspose F.upper * D⁻¹) * P⁻¹ * ((P * D * P⁻¹) * N)
    group
  refine ⟨⟨M, F.perm⁻¹, E * N, hM, hE.inUpperBorel.mul hN.inUpperBorel, he⟩, rfl, fun i j => ?_⟩
  have hEd : E.val = diagonal (p ∘ F.perm.symm) := by
    ext i j
    change (permBlock F.perm * diagonal p * permBlock F.perm⁻¹ :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j = _
    rw [permBlock_mul_mul_permBlock_apply]
    change diagonal p (F.perm.symm i) (F.perm.symm j) = _
    by_cases h : i = j
    · subst j
      simp
    · rw [diagonal_apply_ne _ (F.perm.symm.injective.ne h), diagonal_apply_ne _ h]
  change (E.val * F.lower.valᵀ) i j = _
  rw [hEd, Matrix.diagonal_mul, Matrix.transpose_apply]
  rfl

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V]

/-- The pivot values of the transpose read the original upper tail in column order. -/
theorem matrixPivotValues_transpose {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}
    (F : LowerBruhatForm (m := m) (K := K) A) (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (j : Fin (m + 1)) :
    matrixPivotValues ν ψ (pivotTranspose A) j = ψ (val0 ν (F.upper.val j j)) := by
  obtain ⟨G, hg, hval⟩ := F.exists_transposeForm
  rw [matrixPivotValues_eq ν ψ G, pivotValues, hval, hg]
  change ψ (val0 ν (F.upper.val (F.perm.symm (F.perm j)) (F.perm.symm (F.perm j)) *
    F.lower.val (F.perm j) (F.perm j))) = _
  rw [Equiv.symm_apply_apply, F.lowerUni.2, mul_one]

end LowerBruhatForm
end Counting
