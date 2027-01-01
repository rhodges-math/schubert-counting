module

public import SchubertCounting.Paper.CountingPerturbCyclicLeast

/-! # The relative change of target

A change of coordinates here means the formal map between relative variations at the indicated
scalar centers. For the change of target `g ↦ R(g)` the relative variations of `g` are the blocks
`I_h + b_e` at the lower positions `e` (`varBlk`), with variables `LowerPos n × Fin h × Fin h`. By
the bordered squares, row `r` of `U(g̃)⁻¹` on the columns `r, …, n-1` is the last block row of the
inverse of the perturbed bordered square `rotPert` (`invU_row_blockPert`). With
`R(g)_{ij} = W_{i'j'} g_{jj}` (`i' = n-1-i`), the relative variation of `R(g̃)` at the lower
position `e = (i, j)` is

  `rotChange g h (e, a, b) = ∑_c Ñ⁻¹_{(a,last),(c,x)} (B_{jj})_{cb} / N⁻¹_{last,x} - δ_{ab}`,

`x = i - j`, the formal map of the target change. It has no constant term
(`constantCoeff_rotChange`) and integral coefficients (`rotChange_mem`).
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries Equiv

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n : ℕ}

/-- A variable is an integral series. -/
theorem X_mem_intSeries_of {σ : Type*} (s : σ) : (X s : MvPowerSeries σ K) ∈ intSeries v σ := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · rw [AddValuation.map_one]
  · rw [AddValuation.map_zero]; exact le_top

/-- **The relative blocks of the varied target**: `I_h + b_e` at the lower position `(r, c)`,
with the entries of `b_e` the variables `(e, a, d)`. -/
noncomputable def varBlk (h : ℕ) (r c : Fin n) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (LowerPos n × Fin h × Fin h) K) :=
  1 + Matrix.of fun a d => if hc : c ≤ r then X (LowerPos.mk r c hc, a, d) else 0

/-- The relative variations `I_h + b_e` have integral entries. -/
theorem varBlk_mem (h : ℕ) (r c : Fin n) (a d : Fin h) :
    varBlk (K := K) h r c a d ∈ intSeries v _ := by
  rw [varBlk, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  refine add_mem ?_ ?_
  · split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  · split_ifs
    exacts [X_mem_intSeries_of _, Subring.zero_mem _]

/-- The relative variations `I_h + b_e` have constant term `I_h`. -/
theorem varBlk_const (h : ℕ) (r c : Fin n) :
    (varBlk (K := K) h r c).map constantCoeff = 1 := by
  ext a d
  rw [Matrix.map_apply, varBlk, Matrix.add_apply, Matrix.of_apply, map_add,
    ← Matrix.map_apply (f := constantCoeff), Matrix.map_one _ (map_zero _) (map_one _)]
  split_ifs
  · rw [constantCoeff_X, add_zero]
  · rw [map_zero, add_zero]

/-- The linear coefficients of the relative blocks. -/
theorem linCoeff_varBlk (h : ℕ) (r c : Fin n) (a d : Fin h) (e : LowerPos n) (α β : Fin h) :
    linCoeff (e, α, β) (varBlk (K := K) h r c a d) =
      if e.row = r ∧ e.col = c ∧ a = α ∧ d = β then 1 else 0 := by
  rw [varBlk, Matrix.add_apply, Matrix.of_apply, linCoeff_add, Matrix.one_apply]
  have h1 : linCoeff (e, α, β) (if a = d then (1 : MvPowerSeries _ K) else 0) = 0 := by
    split_ifs
    · exact linCoeff_one _
    · exact map_zero _
  rw [h1, zero_add]
  split_ifs with hc hcond hcond
  · rw [linCoeff_X, ite_eq_left_iff.2]
    intro hne
    exact absurd (by
      obtain ⟨h1, h2, h3, h4⟩ := hcond
      rw [h3, h4]; congr 1; exact LowerPos.ext h1 h2) hne
  · rw [linCoeff_X, ite_eq_right_iff.2]
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact absurd ⟨rfl, rfl, rfl, rfl⟩ hcond
  · exact absurd (hcond.2.1 ▸ hcond.1 ▸ e.col_le_row) hc
  · exact map_zero _

/-- The row counting identity for the bordered square of row `r`. -/
theorem rot_hk (r : Fin n) : r.val + (n - 1 - r.val) + 1 = n := by omega

/-- The size of the bordered corner of row `r` is below `n`. -/
theorem rot_lt (r : Fin n) : n - 1 - r.val < n := by omega

/-- The bordered square of row `r` of the target (`k = n - 1 - r`). -/
def rotSq (T : Matrix (Fin n) (Fin n) K) (r : Fin n) :
    Matrix (Fin (n - 1 - r.val + 1)) (Fin (n - 1 - r.val + 1)) K :=
  borderSq T (rowsFrom r (rot_hk r)) (colsTo (rot_lt r))

/-- The perturbed bordered square of row `r`, for the varied target `g(I_h + b)`. -/
noncomputable def rotPert (T : Matrix (Fin n) (Fin n) K) (h : ℕ) (r : Fin n) :
    Matrix (Fin h × Fin (n - 1 - r.val + 1)) (Fin h × Fin (n - 1 - r.val + 1))
      (MvPowerSeries (LowerPos n × Fin h × Fin h) K) :=
  blockPert (rotSq T r) (borderBlk (varBlk h) (rowsFrom r (rot_hk r)) (colsTo (rot_lt r)))

/-- The column `x = i - j` of the bordered square of row `n - 1 - i` read at the position
`(i, j)` of `R(g)`. -/
def rotIdx (e : LowerPos n) : Fin (n - 1 - e.row.rev.val + 1) :=
  ⟨e.row.val - e.col.val, by have := Fin.le_def.1 e.col_le_row; rw [Fin.val_rev]; omega⟩

/-- The row index of a lower position in its bordered square is its reversed column. -/
theorem rowsFrom_rotIdx (e : LowerPos n) :
    rowsFrom e.row.rev (rot_hk e.row.rev) (rotIdx e) = e.col.rev := by
  have := Fin.le_def.1 e.col_le_row
  ext
  simp only [rowsFrom, rotIdx, Fin.val_rev]
  omega

/-- **The relative change of target**: the relative variation of `R(g̃)` at the lower position
`e = (i, j)`, entry `(a, b)`, as a series in the relative variations `b` of `g`. -/
noncomputable def rotChange (T : Matrix (Fin n) (Fin n) K) (h : ℕ)
    (p : LowerPos n × Fin h × Fin h) : MvPowerSeries (LowerPos n × Fin h × Fin h) K :=
  ∑ c, C ((rotSq T p.1.row.rev)⁻¹ (Fin.last _) (rotIdx p.1))⁻¹ *
      (rotPert T h p.1.row.rev)⁻¹ (p.2.1, Fin.last _) (c, rotIdx p.1) *
        varBlk h p.1.col p.1.col c p.2.2 -
    (1 : Matrix (Fin h) (Fin h) (MvPowerSeries (LowerPos n × Fin h × Fin h) K)) p.2.1 p.2.2

variable {T : Matrix (Fin n) (Fin n) K}

/-- The bordered square of a Monge target is nonsingular. -/
theorem rotSq_det_ne_zero (hT : IsMongeTarget v T) (r : Fin n) : (rotSq T r).det ≠ 0 :=
  border_det_ne_zero hT r (rot_hk r)

/-- The last row of the inverse bordered square of a Monge target has nonzero entries. -/
theorem rotSq_inv_ne_zero (hT : IsMongeTarget v T) (r : Fin n) (x : Fin (n - 1 - r.val + 1)) :
    (rotSq T r)⁻¹ (Fin.last _) x ≠ 0 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact mul_ne_zero (inv_ne_zero (rotSq_det_ne_zero hT r)) (border_adj_ne_zero hT r (rot_hk r) x)

/-- The perturbed bordered square of a Monge target has unit determinant. -/
theorem isUnit_rotPert (hT : IsMongeTarget v T) (h : ℕ) (r : Fin n) :
    IsUnit (rotPert T h r).det := by
  obtain ⟨w, -, hdw⟩ := exists_det_blockPert (isUniqueLeast_border_inc hT r (rot_hk r))
    (borderBlk_mem (varBlk_mem h) (rowsFrom r (rot_hk r)) (colsTo (rot_lt r)))
    (borderBlk_const (varBlk_const h) (rowsFrom r (rot_hk r)) (colsTo (rot_lt r)))
  exact IsUnit.of_mul_eq_one _ hdw

/-- **The change of target has no constant term.** -/
theorem constantCoeff_rotChange (hT : IsMongeTarget v T) (h : ℕ)
    (p : LowerPos n × Fin h × Fin h) : constantCoeff (rotChange T h p) = 0 := by
  have hne := rotSq_inv_ne_zero hT p.1.row.rev (rotIdx p.1)
  have hc : ∀ c, constantCoeff ((rotPert T h p.1.row.rev)⁻¹ (p.2.1, Fin.last _)
      (c, rotIdx p.1)) = (rotSq T p.1.row.rev)⁻¹ (Fin.last _) (rotIdx p.1) *
        (1 : Matrix (Fin h) (Fin h) K) p.2.1 c := fun c =>
    constantCoeff_inv_blockPert (rotSq_det_ne_zero hT p.1.row.rev)
      (borderBlk_const (varBlk_const h) (rowsFrom _ (rot_hk p.1.row.rev)) (colsTo (rot_lt _)))
      (isUnit_rotPert hT h p.1.row.rev) (p.2.1, Fin.last _) (c, rotIdx p.1)
  rw [rotChange, map_sub, map_sum, sub_eq_zero]
  have hv : ∀ c, constantCoeff (varBlk (K := K) h p.1.col p.1.col c p.2.2) =
      (1 : Matrix (Fin h) (Fin h) K) c p.2.2 := fun c => by
    rw [← Matrix.map_apply (f := constantCoeff), varBlk_const]
  simp only [map_mul, constantCoeff_C, hv]
  rw [← Matrix.map_apply (f := constantCoeff), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [hc, Matrix.one_apply]
  rw [sum_eq_single p.2.1]
  · simp only [↓reduceIte, mul_one]
    rw [inv_mul_cancel₀ hne, one_mul]
  · intro c _ hc'; simp [Ne.symm hc']
  · simp

/-- **The change of target is integral.** -/
theorem rotChange_mem (hT : IsMongeTarget v T) (h : ℕ) (p : LowerPos n × Fin h × Fin h) :
    rotChange T h p ∈ intSeries v _ := by
  have hne := rotSq_inv_ne_zero hT p.1.row.rev (rotIdx p.1)
  refine sub_mem (sum_mem fun c _ => mul_mem ?_ (varBlk_mem h _ _ _ _)) ?_
  · have := (inv_blockPert (isUniqueLeast_border_inc hT p.1.row.rev (rot_hk p.1.row.rev))
      (borderBlk_mem (varBlk_mem h) (rowsFrom _ (rot_hk p.1.row.rev)) (colsTo (rot_lt _)))
      (borderBlk_const (varBlk_const h) (rowsFrom _ (rot_hk p.1.row.rev)) (colsTo (rot_lt _)))
      (cofUnique_border hT (rowsFrom_strictMono _ _) (colsTo_strictMono _)) p.2.1 c
      (Fin.last _) (rotIdx p.1)).2 hne
    exact this
  · rw [Matrix.one_apply]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]

end Counting
