module

public import SchubertCounting.Paper.CountingFoldedGeneric

/-! # A long Frobenius orbit avoids every bad wrap -/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {K L M D : Type*} [Field K] [Field L] [Field M]
variable [Algebra K L] [Algebra K M] [Algebra L M] [DivisionRing D]
variable [Algebra L D] [Algebra M D] [IsScalarTower L M D] {a l m q : ℕ}

private theorem foldedShift_isUnit {R : Type*} [DivisionRing R] {z : R} (hz : z ≠ 0) :
    IsUnit (foldedShift (m := m) z) := by
  apply (isUnit_pow_iff (Nat.succ_ne_zero m)).mp
  rw [foldedShift_pow_cycle]
  exact hz.isUnit.map (Matrix.scalar (Fin (m + 1)))

/-- At the generator of a Frobenius orbit longer than the matrix size, a generically full
covariant affine pencil is still full. -/
theorem foldedWrap_at_orbit (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (τ : M ≃ₐ[K] M)
    (hτ : ∀ x, τ (algebraMap L M x) = algebraMap L M (σ x))
    (c : Fin l → Fin (m + 1) → L) (A : Fin l → Matrix (Fin a) (Fin a) D)
    (ρ : D →+* D) (hρ : ∀ x, ρ (algebraMap M D x) = algebraMap M D (τ x))
    (hA : ∀ f p r, ρ (A f p r) = A f p r) (β : M) (hβ0 : β ≠ 0)
    (hβ : Function.Injective (fun i : Fin q => (τ ^ i.val) β))
    (hSize : a * (m + 1) < q)
    (hFull : IsUnit (affZ (foldedWrapLower σ c A) (foldedWrapUpper σ c A))) :
    IsUnit (foldedWrapPencil σ c (algebraMap L D) A (algebraMap M D β)) := by
  classical
  let F (z : M) := foldedWrapPencil σ c (algebraMap L D) A (algebraMap M D z)
  let P₀ := foldedWrapLower σ c A
  let P₁ := foldedWrapUpper σ c A
  have hLift (x : L) : ρ (algebraMap L D x) = algebraMap L D (σ x) := by
    rw [IsScalarTower.algebraMap_apply L M D x, hρ, hτ,
      IsScalarTower.algebraMap_apply L M D (σ x)]
  have hEval (z : M) : F z = P₀ + z • P₁ := by
    change foldedWrapPencil σ c (algebraMap L D) A (algebraMap M D z) = _
    rw [foldedWrapPencil_affine _ _ _ _ _ (fun x => Algebra.commutes z x),
      foldedBlocks_eq_tensMat, foldedBlocks_eq_tensMat]
    refine Matrix.ext fun i j => ?_
    simp only [P₀, P₁, foldedWrapLower, foldedWrapUpper, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Algebra.smul_def]
  have hStep (x : M) (hx : x ≠ 0) : IsUnit (F (τ x)) → IsUnit (F x) := by
    intro hNext
    let J := foldedRepeatHom (a := a) (foldedShift (m := m) (algebraMap M D (τ x)))
    have hCentral (r : D) : Commute (ρ (algebraMap M D x)) r := by
      rw [hρ]
      exact Algebra.commutes _ _
    have hC := foldedWrapPencil_covariance σ hσ c (algebraMap L D) A ρ hLift hA
      (algebraMap M D x) hCentral
    rw [hρ] at hC
    have he : F (τ x) * J = J * (F x).map ρ := hC
    have hJ : IsUnit J := (foldedShift_isUnit (m := m)
      ((map_ne_zero (algebraMap M D)).mpr ((map_ne_zero τ).mpr hx))).map foldedRepeatHom
    have hRep : (F x).map ρ = Ring.inverse J * (F (τ x) * J) := by
      rw [he, ← mul_assoc, Ring.inverse_mul_cancel _ hJ, one_mul]
    apply (SkewFields.isUnit_map_iff ρ (F x)).mp
    rw [hRep]
    exact (isUnit_ringInverse.mpr hJ).mul (hNext.mul hJ)
  let T := Finset.univ.image fun i : Fin q => (τ ^ i.val) β
  have hT : a * (m + 1) < T.card := by
    simpa only [T, Finset.card_image_of_injective Finset.univ hβ, Finset.card_univ,
      Fintype.card_fin] using hSize
  have hr : a * (m + 1) ≤ rightRank (affZ P₀ P₁) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      card_le_rightRank_of_ker _ ((isUnit_iff_mulVec_eq_zero _).mp hFull)
  obtain ⟨z, hz, hRank⟩ := exists_good_scalar P₀ P₁ hr T hT
  have hU : IsUnit (F z) := by
    rw [hEval]
    apply (isUnit_iff_rightNullity_eq_zero _).mpr
    have hn := rightRank_add_rightNullity (P₀ + z • P₁)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hn
    omega
  change IsUnit (F β)
  by_contra hBad
  have hEvery (j : ℕ) : ¬ IsUnit (F ((τ ^ j) β)) := by
    induction j with
    | zero => simpa only [pow_zero, AlgEquiv.one_apply] using hBad
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply]
      exact mt (hStep _ ((map_ne_zero (τ ^ j)).mpr hβ0)) ih
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  exact hEvery i.val hU

end Counting
