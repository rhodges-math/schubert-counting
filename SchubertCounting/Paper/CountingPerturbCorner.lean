module

public import SchubertCounting.Paper.CountingPerturbCornerBlock
public import SchubertCounting.Paper.CountingPerturbMonge
public import SchubertCounting.Paper.CountingPerturbUpdateDet

/-! # Corners of the perturbed target

Let `g` be a lower target with strictly Monge values (`IsMongeTarget`), and perturb its entries
in blocks: `g(B)_{rc} = g_{rc} B_{rc}` (`pertTarget`), with `B_{rc}` integral `h × h` series. For
`1 ≤ k ≤ n` the bottom left corner of `g` of size `k` uses the last `k` rows and the first `k`
columns.

* Its determinant is nonzero, by the increasing matching (`bottomLeftMinor_ne_zero_pert`).
* The block matching rule applies to the corners: the normalized corner determinant of `g(B)` is
  integral (`det_corner_pert`), and the blocks of its inverse are zero or integral after division
  by the scalar inverse entry (`inv_corner_pert`).
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries LinearOrderedAddCommGroupWithTop Equiv

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- The target perturbed in blocks: the block at `(r, c)` is `g_{rc} B_{rc}`. -/
noncomputable def pertTarget (T : Matrix (Fin n) (Fin n) K)
    (B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :=
  fun r c => (C (T r c) : MvPowerSeries σ K) • B r c

/-- A corner of the perturbed target, flattened, is the block perturbation of the scalar
corner. -/
theorem flatBlk_corner_pertTarget (T : Matrix (Fin n) (Fin n) K)
    (B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) (j : ℕ) (hj : j ≤ n) :
    flatBlk ((pertTarget T B).submatrix (botRows j hj) (leftCols j hj)) =
      blockPert (T.submatrix (botRows j hj) (leftCols j hj))
        (fun r c => B (botRows j hj r) (leftCols j hj c)) := by
  funext x y
  simp only [flatBlk, blockPert, pertTarget, Matrix.submatrix_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- The increasing matching of a corner has finite cost. -/
theorem matchCost_corner_ne_top {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    (j : ℕ) (hj : j ≤ n) :
    matchCost v (T.submatrix (botRows j hj) (leftCols j hj)) 1 ≠ ⊤ := by
  refine sum_induction _ (· ≠ ⊤) (fun a b ha hb => add_ne_top.2 ⟨ha, hb⟩) zero_ne_top
    fun c _ => fun h0 => ?_
  refine hT.ne_zero (botRows j hj c) (leftCols j hj c) ?_ ((AddValuation.top_iff v).1 h0)
  simp only [botRows, leftCols, Fin.le_def]
  omega

/-- The corners have unique least cost matchings. -/
theorem exists_isUniqueLeast_corner {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    (j : ℕ) (hj : j ≤ n) :
    ∃ σ₀ : Perm (Fin j), IsUniqueLeast v (T.submatrix (botRows j hj) (leftCols j hj)) σ₀ :=
  exists_isUniqueLeast_square hT (botRows_strictMono hj) (leftCols_strictMono hj)
    ⟨1, matchCost_corner_ne_top hT j hj⟩

/-- **The corner determinants of the target are nonzero**. -/
theorem bottomLeftMinor_ne_zero_pert {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    (j : ℕ) (hj : j ≤ n) : bottomLeftMinor T j hj ≠ 0 := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isUniqueLeast_corner hT j hj
  have := (val_det_sub_lt hσ₀).2
  intro h0
  rw [bottomLeftMinor] at h0
  rw [h0, AddValuation.map_zero] at this
  exact hσ₀.1 this.symm

/-- **Normalized corner determinants are integral** (by the block matching rule): for integral
blocks `B` the corner determinant of `g(B)` divided by the `h`th power of that of `g` is integral,
and reduces to the product of the `det B` along the least matching. -/
theorem det_corner_pert {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (j : ℕ) (hj : j ≤ n) :
    ∃ σ₀ : Perm (Fin j),
      C ((bottomLeftMinor T j hj ^ h)⁻¹) *
          (flatBlk ((pertTarget T B).submatrix (botRows j hj) (leftCols j hj))).det ∈
        intSeries v σ ∧
      IsPosSeries v (C ((bottomLeftMinor T j hj ^ h)⁻¹) *
          (flatBlk ((pertTarget T B).submatrix (botRows j hj) (leftCols j hj))).det -
        ∏ c, (B (botRows j hj (σ₀ c)) (leftCols j hj c)).det) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isUniqueLeast_corner hT j hj
  rw [flatBlk_corner_pertTarget]
  exact ⟨σ₀, det_blockPert hσ₀ fun r c a b => hB _ _ a b⟩

/-- **Inverse corners** (by the block matching rule): for integral blocks `B` with constant term
`I_h`, each block of the inverse corner of `g(B)` is zero where the scalar inverse entry is zero,
and otherwise integral after division by it. -/
theorem inv_corner_pert {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (hB0 : ∀ r c, (B r c).map constantCoeff = 1)
    (j : ℕ) (hj : j ≤ n) (a b : Fin h) (r c : Fin j) :
    ((T.submatrix (botRows j hj) (leftCols j hj))⁻¹ r c = 0 →
      (flatBlk ((pertTarget T B).submatrix (botRows j hj) (leftCols j hj)))⁻¹ (a, r) (b, c) =
        0) ∧
    ((T.submatrix (botRows j hj) (leftCols j hj))⁻¹ r c ≠ 0 →
      C (((T.submatrix (botRows j hj) (leftCols j hj))⁻¹ r c)⁻¹) *
        (flatBlk ((pertTarget T B).submatrix (botRows j hj) (leftCols j hj)))⁻¹ (a, r) (b, c) ∈
          intSeries v σ) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isUniqueLeast_corner hT j hj
  have hcof : ∀ r c, CofUnique v (T.submatrix (botRows j hj) (leftCols j hj)) r c := fun r c =>
    cofUnique_square hT (botRows_strictMono hj) (leftCols_strictMono hj) r c
  have key := inv_blockPert hσ₀ (B := fun r c => B (botRows j hj r) (leftCols j hj c))
    (fun r c a b => hB _ _ a b) (fun r c => hB0 _ _) hcof a b r c
  rw [flatBlk_corner_pertTarget]
  exact key

end Counting
