module

public import SchubertCounting.Paper.CountingPerturbCorner

/-! # The relative blocks of `τ`

Let `g` be a lower target with strictly Monge values, `g = U₀ P_{w₀} τ₀ V₀` its factorization
(4.3), and `g(B) = U P_{w₀} τ V` the factorization of its perturbation in blocks
(`pertTarget`), with `B` integral of constant term `I_h`. The inverse of the corner of `g(B)` of
size `k + 1` has bottom left block `τ_k⁻¹` (`corner_inv_bottomLeft`), so the block matching rule
shows that `τ₀_k τ_k⁻¹` is integral (`tau_inv_pert`). Its constant term is `I_h`
(`constCoeff_tau_inv`), so its inverse `τ₀_k⁻¹ τ_k` is integral too (`tau_pert`): the relative
blocks of `τ⁻¹`, and hence of `τ`, have integral Taylor coefficients.
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries LinearOrderedAddCommGroupWithTop Equiv Matrix

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

section Blocks

variable {R : Type*} [CommRing R]

/-- The block matrix of a matrix indexed by `Fin h × α` (inverse to `flatBlk`). -/
def unflatBlk {α β : Type*} (X : Matrix (Fin h × α) (Fin h × β) R) :
    Matrix α β (Matrix (Fin h) (Fin h) R) :=
  fun i j => Matrix.of fun a b => X (a, i) (b, j)

omit [CommRing R] in
/-- Flattening undoes unflattening. -/
theorem flatBlk_unflatBlk {α β : Type*} (X : Matrix (Fin h × α) (Fin h × β) R) :
    flatBlk (unflatBlk X) = X := rfl

omit [CommRing R] in
/-- Flattening is injective. -/
theorem flatBlk_injective {α β : Type*} :
    Function.Injective (flatBlk : Matrix α β (Matrix (Fin h) (Fin h) R) → _) :=
  fun _ _ hXY => funext fun i => funext fun j => Matrix.ext fun a b =>
    congrFun (congrFun hXY (a, i)) (b, j)

/-- The inverse of the flattening, in blocks, is a left inverse. -/
theorem unflatBlk_inv_mul {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α (Matrix (Fin h) (Fin h) R)) (hX : IsUnit (flatBlk X).det) :
    unflatBlk (flatBlk X)⁻¹ * X = 1 := by
  apply flatBlk_injective
  rw [flatBlk_mul, flatBlk_unflatBlk, Matrix.nonsing_inv_mul _ hX, flatBlk_one]

/-- A matrix with entries in a subring has its determinant in the subring. -/
theorem det_mem_subring {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have hmap : S.subtype.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := rfl
  rw [← hmap, ← RingHom.map_det]
  exact SetLike.coe_mem _

/-- A matrix with entries in a subring has its adjugate in the subring. -/
theorem adjugate_mem_subring {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Subring R)
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ∈ S) (i j : ι) : A.adjugate i j ∈ S := by
  rw [adjugate_apply]
  refine det_mem_subring S _ fun r c => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact hA r c

/-- The inverse of the image of a matrix with unit determinant under a ring map. -/
theorem map_nonsing_inv {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (A : Matrix ι ι R) (hA : IsUnit A.det) : (A.map f)⁻¹ = A⁻¹.map f := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ hA, map_one]

end Blocks

/-- The corner of the perturbed target has a unit determinant. -/
theorem isUnit_det_corner_pert {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (hB0 : ∀ r c, (B r c).map constantCoeff = 1)
    (j : ℕ) (hj : j ≤ n) :
    IsUnit (flatBlk ((pertTarget T B).submatrix (botRows j hj) (leftCols j hj))).det := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isUniqueLeast_corner hT j hj
  obtain ⟨w, -, hw⟩ := exists_det_blockPert hσ₀
    (B := fun r c => B (botRows j hj r) (leftCols j hj c)) (fun r c a b => hB _ _ a b)
    (fun r c => hB0 _ _)
  rw [← flatBlk_corner_pertTarget] at hw
  exact IsUnit.of_mul_eq_one _ hw

/-- The scalar inverse corner has bottom left entry `τ₀_k⁻¹`. -/
theorem corner_inv_scalar {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {U₀ τ₀ V₀ : Matrix (Fin n) (Fin n) K} (hU₀ : IsUpperUni U₀) (hτ₀ : IsDiagUnit τ₀)
    (hV₀ : IsUpperUni V₀) (hT₀ : T = U₀ * permBlock Fin.revPerm * τ₀ * V₀) {k : ℕ}
    (hk : k + 1 ≤ n) :
    (T.submatrix (botRows (k + 1) hk) (leftCols (k + 1) hk))⁻¹ (Fin.last k) 0 *
      τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩ = 1 := by
  have h1 := Matrix.nonsing_inv_mul (T.submatrix (botRows (k + 1) hk) (leftCols (k + 1) hk))
    (isUnit_iff_ne_zero.mpr (bottomLeftMinor_ne_zero_pert hT (k + 1) hk))
  rw [hT₀] at h1 ⊢
  exact corner_inv_bottomLeft hU₀ hτ₀ hV₀ hk h1

variable {T : Matrix (Fin n) (Fin n) K}
  {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
  {U₀ τ₀ V₀ : Matrix (Fin n) (Fin n) K}
  {U τ V : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))}

/-- The inverse of `τ_k` is the bottom left block of the inverse corner. -/
theorem tau_inv_eq_corner (hT : IsMongeTarget v T) (hB : ∀ r c a b, B r c a b ∈ intSeries v σ)
    (hB0 : ∀ r c, (B r c).map constantCoeff = 1) (hU : IsUpperUni U) (hτ : IsDiagUnit τ)
    (hV : IsUpperUni V) (hG : pertTarget T B = U * permBlock Fin.revPerm * τ * V) {k : ℕ}
    (hk : k + 1 ≤ n) :
    (τ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ = unflatBlk
      (flatBlk ((pertTarget T B).submatrix (botRows (k + 1) hk) (leftCols (k + 1) hk)))⁻¹
        (Fin.last k) 0 := by
  have hW := unflatBlk_inv_mul _ (isUnit_det_corner_pert hT hB hB0 (k + 1) hk)
  rw [hG] at hW ⊢
  exact Matrix.inv_eq_left_inv (corner_inv_bottomLeft hU hτ hV hk hW)

/-- **The relative blocks of `τ⁻¹` are integral**: `τ₀_k τ_k⁻¹` has integral entries.
-/
theorem tau_inv_pert (hT : IsMongeTarget v T) (hB : ∀ r c a b, B r c a b ∈ intSeries v σ)
    (hB0 : ∀ r c, (B r c).map constantCoeff = 1) (hU₀ : IsUpperUni U₀) (hτ₀ : IsDiagUnit τ₀)
    (hV₀ : IsUpperUni V₀) (hT₀ : T = U₀ * permBlock Fin.revPerm * τ₀ * V₀) (hU : IsUpperUni U)
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hG : pertTarget T B = U * permBlock Fin.revPerm * τ * V) {k : ℕ} (hk : k + 1 ≤ n)
    (a b : Fin h) :
    C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩) * (τ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ a b ∈
      intSeries v σ := by
  have hs := corner_inv_scalar hT hU₀ hτ₀ hV₀ hT₀ hk
  have hs0 : (T.submatrix (botRows (k + 1) hk) (leftCols (k + 1) hk))⁻¹ (Fin.last k) 0 ≠ 0 :=
    left_ne_zero_of_mul_eq_one hs
  have hinv := (inv_corner_pert hT hB hB0 (k + 1) hk a b (Fin.last k) 0).2 hs0
  rw [← eq_inv_of_mul_eq_one_right hs] at hinv
  rw [tau_inv_eq_corner hT hB hB0 hU hτ hV hG hk]
  exact hinv

/-- The constant term of `τ_k⁻¹` is `τ₀_k⁻¹ I_h`. -/
theorem constCoeff_tau_inv (hT : IsMongeTarget v T) (hB : ∀ r c a b, B r c a b ∈ intSeries v σ)
    (hB0 : ∀ r c, (B r c).map constantCoeff = 1) (hU₀ : IsUpperUni U₀) (hτ₀ : IsDiagUnit τ₀)
    (hV₀ : IsUpperUni V₀) (hT₀ : T = U₀ * permBlock Fin.revPerm * τ₀ * V₀) (hU : IsUpperUni U)
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hG : pertTarget T B = U * permBlock Fin.revPerm * τ * V) {k : ℕ} (hk : k + 1 ≤ n) :
    (τ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹.map constantCoeff =
      algebraMap K _ (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ := by
  set Tk := T.submatrix (botRows (k + 1) hk) (leftCols (k + 1) hk)
  set φ : K →+* Matrix (Fin h) (Fin h) K := algebraMap K _
  have hTk : IsUnit Tk.det := isUnit_iff_ne_zero.mpr (bottomLeftMinor_ne_zero_pert hT (k + 1) hk)
  -- the constant terms of the corner are the scalar corner, in blocks
  have hc : (flatBlk ((pertTarget T B).submatrix (botRows (k + 1) hk)
      (leftCols (k + 1) hk))).map constantCoeff = flatBlk (Tk.map φ) := by
    funext x y
    have := congrFun (congrFun (hB0 (botRows (k + 1) hk x.2) (leftCols (k + 1) hk y.2)) x.1) y.1
    simp only [Matrix.map_apply] at this
    simp only [Matrix.map_apply, flatBlk, pertTarget, Matrix.submatrix_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, constantCoeff_C, this, φ, Tk, Matrix.algebraMap_matrix_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have hflat : (flatBlk (Tk.map φ))⁻¹ = flatBlk (Tk⁻¹.map φ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← flatBlk_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Matrix.nonsing_inv_mul _ hTk, map_one, flatBlk_one]
  have hs := corner_inv_scalar hT hU₀ hτ₀ hV₀ hT₀ hk
  rw [tau_inv_eq_corner hT hB hB0 hU hτ hV hG hk, ← eq_inv_of_mul_eq_one_left hs]
  ext a b
  have h1 := congrFun (congrFun (map_nonsing_inv constantCoeff _
    (isUnit_det_corner_pert hT hB hB0 (k + 1) hk)) (a, Fin.last k)) (b, 0)
  rw [hc, hflat] at h1
  simp only [Matrix.map_apply] at h1
  simp only [Matrix.map_apply, unflatBlk, Matrix.of_apply]
  rw [← h1]
  rfl

/-- **The relative blocks of `τ` are integral**: `τ₀_k⁻¹ τ_k` has integral entries. -/
theorem tau_pert (hT : IsMongeTarget v T) (hB : ∀ r c a b, B r c a b ∈ intSeries v σ)
    (hB0 : ∀ r c, (B r c).map constantCoeff = 1) (hU₀ : IsUpperUni U₀) (hτ₀ : IsDiagUnit τ₀)
    (hV₀ : IsUpperUni V₀) (hT₀ : T = U₀ * permBlock Fin.revPerm * τ₀ * V₀) (hU : IsUpperUni U)
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hG : pertTarget T B = U * permBlock Fin.revPerm * τ * V) {k : ℕ} (hk : k + 1 ≤ n)
    (a b : Fin h) :
    C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * τ ⟨k, by omega⟩ ⟨k, by omega⟩ a b ∈ intSeries v σ := by
  set t₀ := τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩
  set t := τ ⟨k, by omega⟩ ⟨k, by omega⟩
  have ht₀ : t₀ ≠ 0 := right_ne_zero_of_mul_eq_one (corner_inv_scalar hT hU₀ hτ₀ hV₀ hT₀ hk)
  set Rm : Matrix (Fin h) (Fin h) (MvPowerSeries σ K) := (C t₀ : MvPowerSeries σ K) • t⁻¹
  have hRint : ∀ a b, Rm a b ∈ intSeries v σ := fun a b => by
    simp only [Rm, Matrix.smul_apply, smul_eq_mul]
    exact tau_inv_pert hT hB hB0 hU₀ hτ₀ hV₀ hT₀ hU hτ hV hG hk a b
  have hR0 : Rm.map constantCoeff = 1 := by
    have h1 := constCoeff_tau_inv hT hB hB0 hU₀ hτ₀ hV₀ hT₀ hU hτ hV hG hk
    ext a b
    have h2 := congrFun (congrFun h1 a) b
    rw [Matrix.map_apply] at h2
    show constantCoeff ((C t₀ : MvPowerSeries σ K) * t⁻¹ a b) = (1 : Matrix (Fin h) (Fin h) K) a b
    rw [map_mul, constantCoeff_C, h2, Matrix.algebraMap_matrix_apply, Matrix.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ ht₀
    · simp
  -- `t` is a unit block, so `t⁻¹ t = 1`
  have htunit : IsUnit t.det := by
    have h1 := unflatBlk_inv_mul _ (isUnit_det_corner_pert hT hB hB0 (k + 1) hk)
    rw [hG] at h1
    have h2 := corner_inv_bottomLeft hU hτ hV hk h1
    exact (Matrix.isUnit_det_of_left_inverse h2)
  have hRinv : Rm⁻¹ = (C t₀⁻¹ : MvPowerSeries σ K) • t := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ htunit, ← map_mul,
      mul_inv_cancel₀ ht₀, map_one, one_smul]
  have hdet : Rm.det ∈ intSeries v σ := det_mem_subring _ Rm hRint
  have hdet0 : constantCoeff Rm.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hR0, Matrix.det_one]
  have hne : constantCoeff Rm.det ≠ 0 := by
    rw [hdet0]
    exact one_ne_zero
  have hu : IsUnit Rm.det := IsUnit.of_mul_eq_one _ (MvPowerSeries.mul_inv_cancel _ hne)
  have hring : Ring.inverse Rm.det = Rm.det⁻¹ := by
    calc Ring.inverse Rm.det = Ring.inverse Rm.det * (Rm.det * Rm.det⁻¹) := by
          rw [MvPowerSeries.mul_inv_cancel _ hne, mul_one]
      _ = Rm.det⁻¹ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hval : Rm⁻¹ a b ∈ intSeries v σ := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hring]
    exact (intSeries v σ).mul_mem (inv_mem_intSeries hdet (by rw [hdet0, AddValuation.map_one]))
      (adjugate_mem_subring _ Rm hRint a b)
  have h3 := congrFun (congrFun hRinv a) b
  rw [Matrix.smul_apply, smul_eq_mul] at h3
  rw [← h3]
  exact hval

end Counting
