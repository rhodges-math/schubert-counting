module

public import SchubertCounting.Paper.CountingPerturbFactorLDU
public import SchubertCounting.Paper.CountingPerturbCornerTau

/-! # The factorization (4.3) of the perturbed target

Over any ring `Q` of blocks, a matrix `g` whose bottom left corners are all invertible factors
as `g = U P_{w₀} τ V` with `U, V` upper unitriangular and `τ` diagonal with invertible blocks
(`exists_blockFactor`): reversing the rows turns the corners into leading squares, and
elimination (`exists_lowerDiagUpper`) gives `P_{w₀} g = L τ V`, so `U = P_{w₀} L P_{w₀}`. This is
the elimination from the bottom left corner.

For a lower target `g` with strictly Monge values and integral blocks `B` with constant term
`I_h`, the corners of `g(B)` have unit determinants by the block matching rule
(`isUnit_det_corner_pert`), so `g(B)` has the factorization (4.3) over `h × h` blocks of power
series (`exists_factor_pertTarget`), and its relative blocks of `τ` and `τ⁻¹` are integral
(`exists_tau_pert`).
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

section Ring

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The leading squares of `P_{w₀} g` are the bottom left corners of `g` with reversed rows. -/
theorem lead_permBlock_rev (g : Matrix (Fin n) (Fin n) Q) {k : ℕ} (hk : k ≤ n) :
    (permBlock Fin.revPerm * g).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      permBlock Fin.revPerm * g.submatrix (botRows k hk) (leftCols k hk) := by
  ext r c
  rw [Matrix.submatrix_apply, permBlock_mul_apply, permBlock_mul_apply, Fin.revPerm_symm,
    Fin.revPerm_symm, Matrix.submatrix_apply]
  congr 1
  ext
  simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE, botRows]
  omega

/-- `P_{w₀}` is invertible. -/
theorem isUnit_permBlock_rev {k : ℕ} : IsUnit (permBlock Fin.revPerm : Matrix (Fin k) (Fin k) Q) :=
  isUnit_of_left_right permBlock_rev_mul_self permBlock_rev_mul_self

/-- Conjugating a lower unitriangular matrix by `P_{w₀}` gives an upper unitriangular one. -/
theorem IsLowerUni.rev_conj {L : Matrix (Fin n) (Fin n) Q} (hL : IsLowerUni L) :
    IsUpperUni (permBlock Fin.revPerm * L * permBlock Fin.revPerm) := by
  refine ⟨fun r c hrc => ?_, fun k => ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm]
    exact hL.1 _ _ (by simpa using hrc)
  · rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm]
    exact hL.2 _

/-- **The factorization (4.3) over a ring of blocks.** If every bottom left corner of `g` is
invertible, then `g = U P_{w₀} τ V` with `U, V` upper unitriangular and `τ` diagonal with
invertible entries. -/
theorem exists_blockFactor (g : Matrix (Fin n) (Fin n) Q)
    (hg : ∀ k (hk : k ≤ n), IsUnit (g.submatrix (botRows k hk) (leftCols k hk))) :
    ∃ U τ V : Matrix (Fin n) (Fin n) Q, IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      g = U * permBlock Fin.revPerm * τ * V := by
  set P : Matrix (Fin n) (Fin n) Q := permBlock Fin.revPerm
  obtain ⟨L, D, V, hL, hD, hV, he⟩ := exists_lowerDiagUpper (P * g) fun k hk => by
    rw [lead_permBlock_rev g hk]
    exact isUnit_permBlock_rev.mul (hg k hk)
  refine ⟨P * L * P, D, V, hL.rev_conj, hD, hV, ?_⟩
  have hPP : P * P = 1 := permBlock_rev_mul_self
  calc g = P * (P * g) := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    _ = P * L * (P * P) * D * V := by rw [he, hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * L * P * P * D * V := by simp only [Matrix.mul_assoc]

end Ring

section Blocks

variable {R : Type*} [CommRing R] {h : ℕ}

/-- A square of blocks is invertible when its flattening has a unit determinant. -/
theorem isUnit_of_det_flatBlk {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α (Matrix (Fin h) (Fin h) R)) (hX : IsUnit (flatBlk X).det) : IsUnit X := by
  refine isUnit_of_left_right (unflatBlk_inv_mul X hX) (c := unflatBlk (flatBlk X)⁻¹) ?_
  apply flatBlk_injective
  rw [flatBlk_mul, flatBlk_unflatBlk, Matrix.mul_nonsing_inv _ hX, flatBlk_one]

end Blocks

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- **The factorization (4.3) of the perturbed target**: for a lower target `g` with
strictly Monge values and integral blocks `B` with constant term `I_h`, the perturbed target
`g(B)` factors as `U P_{w₀} τ V` over `h × h` blocks of power series. -/
theorem exists_factor_pertTarget {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (hB0 : ∀ r c, (B r c).map constantCoeff = 1) :
    ∃ U τ V : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)),
      IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      pertTarget T B = U * permBlock Fin.revPerm * τ * V :=
  exists_blockFactor _ fun k hk =>
    isUnit_of_det_flatBlk _ (isUnit_det_corner_pert hT hB hB0 k hk)

/-- **The relative blocks of `τ` and `τ⁻¹` are integral**, with the factorization
(4.3) of `g(B)` now proved: given the scalar factorization `g = U₀ P_{w₀} τ₀ V₀`, the perturbed
target factors as `U P_{w₀} τ V`, and `τ₀_k τ_k⁻¹` and `τ₀_k⁻¹ τ_k` have integral entries. -/
theorem exists_tau_pert {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (hB0 : ∀ r c, (B r c).map constantCoeff = 1)
    {U₀ τ₀ V₀ : Matrix (Fin n) (Fin n) K} (hU₀ : IsUpperUni U₀) (hτ₀ : IsDiagUnit τ₀)
    (hV₀ : IsUpperUni V₀) (hT₀ : T = U₀ * permBlock Fin.revPerm * τ₀ * V₀) :
    ∃ U τ V : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)),
      IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      pertTarget T B = U * permBlock Fin.revPerm * τ * V ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n) (a b : Fin h),
        C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩) * (τ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ a b ∈
          intSeries v σ ∧
        C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * τ ⟨k, by omega⟩ ⟨k, by omega⟩ a b ∈
          intSeries v σ := by
  obtain ⟨U, τ, V, hU, hτ, hV, hG⟩ := exists_factor_pertTarget hT hB hB0
  exact ⟨U, τ, V, hU, hτ, hV, hG, fun k hk a b =>
    ⟨tau_inv_pert hT hB hB0 hU₀ hτ₀ hV₀ hT₀ hU hτ hV hG hk a b,
      tau_pert hT hB hB0 hU₀ hτ₀ hV₀ hT₀ hU hτ hV hG hk a b⟩⟩

end Counting
