module

public import SchubertCounting.Paper.CountingPerturbCyclicInverse

/-! # The change of target is the relative variation of `R(g̃)`

For upper unitriangular `W₀`, `W̃` killing the corners of `g` and of the varied target
`g̃ = g(I_h + b)` (for instance `U⁻¹` and `Ũ⁻¹` of (4.3), `invU_mul_eq_zero`), the relative
variation of `R(g̃) = P_{w₀} W̃ P_{w₀} D_{g̃}` at the scalar center `R(g) = P_{w₀} W₀ P_{w₀} D_g`
is the formal map `rotChange` (**`rotChange_eq`**). Thus `rotChange_formal_inverse` is the
assertion that the relative change of target `g ↦ R(g)` has an integral formal inverse.
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries Equiv

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n : ℕ}

/-- **The relative variation of `R(g̃)` is `rotChange`.** -/
theorem rotChange_eq {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) (h : ℕ)
    {W₀ : Matrix (Fin n) (Fin n) K} (hW₀ : IsUpperUni W₀)
    (hW₀g : ∀ r c : Fin n, c.val + r.val + 1 < n → (W₀ * T) r c = 0)
    {W : Matrix (Fin n) (Fin n)
      (Matrix (Fin h) (Fin h) (MvPowerSeries (LowerPos n × Fin h × Fin h) K))}
    (hW : IsUpperUni W)
    (hWg : ∀ r c : Fin n, c.val + r.val + 1 < n → (W * pertTarget T (varBlk h)) r c = 0)
    (e : LowerPos n) (a b : Fin h) :
    C (rotTarget W₀ (Matrix.diagonal fun k => T k k) e.row e.col)⁻¹ *
        rotTarget W (Matrix.diagonal fun k => pertTarget T (varBlk h) k k) e.row e.col a b -
      (1 : Matrix (Fin h) (Fin h) (MvPowerSeries (LowerPos n × Fin h × Fin h) K)) a b =
        rotChange T h (e, a, b) := by
  set r := e.row.rev
  have hk := rot_hk r
  have hx := rowsFrom_rotIdx e
  rw [rotTarget_apply fun r c h => Matrix.diagonal_apply_ne _ h,
    rotTarget_apply fun r c h => Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq]
  have h0 := invU_row_eq r hk (border_det_ne_zero hT r hk) (fun z hz => hW₀.1 r z hz) (hW₀.2 r)
    (fun c hc => hW₀g r c (by omega)) (rotIdx e)
  rw [hx] at h0
  have hX := invU_row_blockPert hW r hk (fun c hc => hWg r c (by omega))
  have hrow : ∀ c, W r e.col.rev a c = (rotPert T h r)⁻¹ (a, Fin.last _) (c, rotIdx e) := by
    intro c
    have := row_eq_inv (isUnit_rotPert hT h r) (Fin.last _) hX a (c, rotIdx e)
    simp only [Matrix.of_apply] at this
    rw [← hx]; exact this
  have hTj : T e.col e.col ≠ 0 := hT.ne_zero _ _ le_rfl
  rw [rotChange, h0, Matrix.mul_apply, mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [hrow c, pertTarget, Matrix.smul_apply, smul_eq_mul, mul_inv, map_mul]
  simp only [rotSq, r]
  have : C (T e.col e.col)⁻¹ * C (T e.col e.col) =
      (1 : MvPowerSeries (LowerPos n × Fin h × Fin h) K) := by
    rw [← map_mul, inv_mul_cancel₀ hTj, map_one]
  linear_combination (C ((borderSq T (rowsFrom e.row.rev (rot_hk _)) (colsTo (rot_lt _)))⁻¹
      (Fin.last _) (rotIdx e))⁻¹ * (rotPert T h e.row.rev)⁻¹ (a, Fin.last _) (c, rotIdx e) *
        varBlk h e.col e.col c b) * this

end Counting
