module

public import SchubertCounting.Paper.CountingTriangleLatticeGaussianCovariance
public import SchubertCounting.Paper.CountingCoeffPathRows

/-! # Bruhat factorization under opposite transpose -/

@[expose] public section

namespace Counting

open Matrix MulOpposite

variable {m : ℕ} {D E : Type*} [DivisionRing D] [DivisionRing E]

local notation "Mat" R => Matrix (Fin (m + 1)) (Fin (m + 1)) R
local notation "U" R => (Mat R)ˣ

/-- Transposition through an anti-isomorphism of the coefficient division rings. -/
def pivotAntiTranspose (f : Dᵐᵒᵖ ≃+* E) (A : U D) : U E :=
  Units.map f.mapMatrix.toMonoidHom (opTrUnit A)

/-- The entries of the anti-transpose. -/
@[simp]
theorem pivotAntiTranspose_apply (f : Dᵐᵒᵖ ≃+* E) (A : U D) (i j : Fin (m + 1)) :
    (pivotAntiTranspose f A).val i j = f (op (A.val j i)) := rfl

/-- The anti-transpose reverses products. -/
theorem pivotAntiTranspose_mul (f : Dᵐᵒᵖ ≃+* E) (A B : U D) :
    pivotAntiTranspose f (A * B) = pivotAntiTranspose f B * pivotAntiTranspose f A := by
  have h : opTrUnit (A * B) = opTrUnit B * opTrUnit A := Units.ext (opTr_mul A.val B.val)
  simp only [pivotAntiTranspose, h, map_mul]

/-- The anti-transpose of a permutation matrix is its inverse. -/
theorem pivotAntiTranspose_perm (f : Dᵐᵒᵖ ≃+* E) (ρ : Equiv.Perm (Fin (m + 1))) :
    pivotAntiTranspose f (permMatrixUnit D (m + 1) ρ) = (permMatrixUnit E (m + 1) ρ)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  ext i j
  rw [pivotAntiTranspose_apply]
  change f (op ((permBlock ρ : Mat D) j i)) = (permBlock ρ⁻¹ : Mat E) i j
  rw [permBlock_apply, permBlock_apply]
  change f (op (if j = ρ i then (1 : D) else 0)) = if i = ρ.symm j then (1 : E) else 0
  have h : j = ρ i ↔ i = ρ.symm j := eq_comm.trans (Equiv.eq_symm_apply ρ).symm
  by_cases he : j = ρ i
  · rw [ite_eq_left he, ite_eq_left (h.mp he), op_one, map_one]
  · rw [ite_eq_right he, ite_eq_right (fun he' => he (h.mpr he')), op_zero, map_zero]

/-- The anti-transpose for the inverse ring isomorphism undoes the anti-transpose. -/
theorem pivotAntiTranspose_inverse (f : Dᵐᵒᵖ ≃+* E) (A : U D) :
    pivotAntiTranspose ((RingEquiv.op f.symm).trans (RingEquiv.opOp D).symm)
      (pivotAntiTranspose f A) = A := by
  apply Units.ext
  ext i j
  simp only [pivotAntiTranspose_apply, RingEquiv.trans_apply, RingEquiv.op_apply_apply,
    unop_op, RingEquiv.symm_apply_apply]
  rfl

namespace LowerBruhatForm

/-- Opposite transpose inverts the pivot permutation. Its upper tail is the
original lower factor transposed and multiplied by the pivot diagonal. -/
theorem exists_antiTransposeForm {A : U D} (F : LowerBruhatForm A) (f : Dᵐᵒᵖ ≃+* E) :
    ∃ G : LowerBruhatForm (pivotAntiTranspose f A), G.perm = F.perm⁻¹ ∧
      ∀ i j, G.upper.val i j =
        f (op (F.upper.val (F.perm.symm i) (F.perm.symm i))) * f (op (F.lower.val j i)) := by
  let p : Fin (m + 1) → E := fun i => f (op (F.upper.val i i))
  have hp (i) : p i ≠ 0 := by
    intro h
    apply (F.upperBorel.2 i).ne_zero
    exact op_injective (f.injective (h.trans (map_zero f).symm))
  let Ld := upperDiagonalUnit p hp
  have hLd : IsDiagUnit Ld.val := by
    refine ⟨fun i j h => diagonal_apply_ne _ h, fun i => ?_⟩
    change IsUnit (diagonal p i i)
    rw [diagonal_apply_eq]
    exact (hp i).isUnit
  let P := permMatrixUnit E (m + 1) F.perm
  let H := P * Ld * P⁻¹
  have hH : IsDiagUnit H.val := isDiagUnit_perm_conj F.perm hLd
  let M := pivotAntiTranspose f F.upper * Ld⁻¹
  have hM : IsLowerUni M.val := by
    change IsLowerUni ((pivotAntiTranspose f F.upper).val * diagonal (fun i => (p i)⁻¹))
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · rw [Matrix.mul_diagonal, pivotAntiTranspose_apply, F.upperBorel.1 _ _ h,
        op_zero, map_zero, zero_mul]
    · rw [Matrix.mul_diagonal, pivotAntiTranspose_apply]
      exact mul_inv_cancel₀ (hp i)
  let N := pivotAntiTranspose f F.lower
  have hN : IsUpperUni N.val := by
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · simp only [N, pivotAntiTranspose_apply, F.lowerUni.1 j i h, op_zero, map_zero]
    · simp only [N, pivotAntiTranspose_apply, F.lowerUni.2, op_one, map_one]
  have hA : pivotAntiTranspose f A = pivotAntiTranspose f F.upper * P⁻¹ * N := by
    simpa only [pivotAntiTranspose_mul, pivotAntiTranspose_perm, mul_assoc] using
      congrArg (pivotAntiTranspose f) F.factor_eq
  have he : pivotAntiTranspose f A = M * (permMatrixUnit E (m + 1) F.perm⁻¹) * (H * N) := by
    rw [map_inv, hA]
    change pivotAntiTranspose f F.upper * P⁻¹ * N =
      (pivotAntiTranspose f F.upper * Ld⁻¹) * P⁻¹ * ((P * Ld * P⁻¹) * N)
    group
  refine ⟨⟨M, F.perm⁻¹, H * N, hM, hH.inUpperBorel.mul hN.inUpperBorel, he⟩, rfl, fun i j => ?_⟩
  have hHd : H.val = diagonal (p ∘ F.perm.symm) := by
    ext i j
    change (permBlock F.perm * diagonal p * permBlock F.perm⁻¹ : Mat E) i j = _
    rw [permBlock_mul_mul_permBlock_apply]
    change diagonal p (F.perm.symm i) (F.perm.symm j) = _
    by_cases h : i = j
    · subst j
      simp
    · rw [diagonal_apply_ne _ (F.perm.symm.injective.ne h), diagonal_apply_ne _ h]
  change (H.val * (pivotAntiTranspose f F.lower).val) i j = _
  rw [hHd, Matrix.diagonal_mul, pivotAntiTranspose_apply]
  rfl

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V]

/-- In the original row order any lower Bruhat form reads the Gaussian pivot values. -/
theorem gaussianValues_one {A : U D} (F : LowerBruhatForm A) (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) : divisionRingOrderedPivotValues ν ψ A 1 = F.pivotValues ν ψ := by
  funext i
  have h := F.gaussian_pivots (F.perm.symm i)
  rw [Equiv.apply_symm_apply] at h
  have hOne : (1 : Equiv.Perm (Fin (m + 1))).symm i = i := rfl
  simp only [divisionRingOrderedPivotValues, map_one, inv_one, one_mul, pivotValues,
    hOne, h.1, h.2]

/-- The transpose reads the original Bruhat diagonal in column order. -/
theorem gaussianValues_antiTranspose {A : U D} (F : LowerBruhatForm A) (f : Dᵐᵒᵖ ≃+* E)
    (ν : AddValuation D (WithTop Γ)) (w : AddValuation E (WithTop Γ))
    (hVal : ∀ x, val0 w (f (op x)) = val0 ν x) (ψ : Γ →+ V) (j : Fin (m + 1)) :
    divisionRingOrderedPivotValues w ψ (pivotAntiTranspose f A) 1 j =
      ψ (val0 ν (F.upper.val j j)) := by
  obtain ⟨G, hg, htail⟩ := F.exists_antiTransposeForm f
  rw [G.gaussianValues_one w ψ, pivotValues, htail, hg]
  change ψ (val0 w (f (op (F.upper.val (F.perm.symm (F.perm j)) (F.perm.symm (F.perm j)))) *
    f (op (F.lower.val (F.perm j) (F.perm j))))) = _
  rw [Equiv.symm_apply_apply, F.lowerUni.2, op_one, map_one, mul_one, hVal]

end LowerBruhatForm

end Counting
