module

public import SchubertCounting.Paper.CountingPerturbCyclicChange
public import SchubertCounting.Paper.CountingPerturbCenterUnique

/-! # The reduced derivative of the change of target

At the scalar center the reduced derivative of the target change is the exponent matrix of the
rotation values `ρ_{rs}`, with the rows ordered by the target positions. This follows by
logarithmic differentiation of the unique leading monomials. The block derivative acts by the same
matrix on every entry.

* **`linPart_rotChange`**: the linear part of the change of target is `κ ⊗ I_h`: the coefficient
  of the variable `(e₀, α, β)` in the entry `(e, a, b)` is `rotKappa T e e₀ · [a = α ∧ b = β]`,
  where `rotKappa` is a scalar computed from the bordered square of row `n - 1 - e.row`;
* `rotExp e e₀ ∈ ℤ`: the exponent of the position `e₀` of `g` in the entry `e` of `R(g)`: the
  increasing matching of the cofactor minus that of the bordered square, plus the diagonal
  `D_g`;
* **`rotKappa_sub_rotExp`**: `κ` reduces to the exponent matrix: `ν(κ_{e e₀} - rotExp e e₀) > 0`,
  by `border_linCoeff_rel` for the scalar perturbation `h = 1`.
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries Equiv

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n : ℕ}

/-- The linear coefficients of the blocks of the perturbed bordered square. -/
theorem linCoeff_borderBlk (h : ℕ) (r : Fin n) (x y : Fin (n - 1 - r.val + 1)) (a d : Fin h)
    (e₀ : LowerPos n) (α β : Fin h) :
    linCoeff (e₀, α, β)
        (borderBlk (varBlk (K := K) h) (rowsFrom r (rot_hk r)) (colsTo (rot_lt r)) x y a d) =
      (if y ≠ Fin.last _ ∧ e₀.row = rowsFrom r (rot_hk r) x ∧ e₀.col = colsTo (rot_lt r) y
        then 1 else 0) * (if a = α ∧ d = β then 1 else 0) := by
  unfold borderBlk
  by_cases hy : y = Fin.last _
  · simp only [hy, ↓reduceIte, ne_eq, not_true_eq_false, false_and, zero_mul, Matrix.one_apply]
    split_ifs
    · exact linCoeff_one _
    · exact map_zero _
  · rw [ite_eq_right hy, linCoeff_varBlk]
    by_cases h1 : e₀.row = rowsFrom r (rot_hk r) x ∧ e₀.col = colsTo (rot_lt r) y
    · simp [hy, h1]
    · simp only [hy, ne_eq, not_false_eq_true, true_and, h1, ↓reduceIte, zero_mul]
      rw [ite_eq_right]
      exact fun h2 => h1 ⟨h2.1, h2.2.1⟩

/-- The scalar factor of the linear coefficients of the inverse of the bordered square of row
`r`, at the varied position `e₀`, entry `(last, x)`. -/
noncomputable def borderLin (T : Matrix (Fin n) (Fin n) K) (r : Fin n) (e₀ : LowerPos n)
    (x : Fin (n - 1 - r.val + 1)) : K :=
  - ∑ x', ∑ y', (rotSq T r)⁻¹ (Fin.last _) x' * rotSq T r x' y' *
    (if y' ≠ Fin.last _ ∧ e₀.row = rowsFrom r (rot_hk r) x' ∧ e₀.col = colsTo (rot_lt r) y'
      then 1 else 0) * (rotSq T r)⁻¹ y' x

/-- **The linear coefficients of the inverse of the perturbed bordered square.** -/
theorem linCoeff_rotPert_inv {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) (h : ℕ)
    (r : Fin n) (e₀ : LowerPos n) (α β a c : Fin h) (x : Fin (n - 1 - r.val + 1)) :
    linCoeff (e₀, α, β) ((rotPert T h r)⁻¹ (a, Fin.last _) (c, x)) =
      borderLin T r e₀ x * (if a = α ∧ c = β then 1 else 0) := by
  rw [rotPert, linCoeff_inv_blockPert (rotSq_det_ne_zero hT r)
    (borderBlk_const (varBlk_const h) _ _) (isUnit_rotPert hT h r), borderLin, neg_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y' _ => ?_
  rw [linCoeff_borderBlk]
  ring

/-- **The matrix `κ` of the reduced derivative of the change of target.** -/
noncomputable def rotKappa (T : Matrix (Fin n) (Fin n) K) (e e₀ : LowerPos n) : K :=
  ((rotSq T e.row.rev)⁻¹ (Fin.last _) (rotIdx e))⁻¹ * borderLin T e.row.rev e₀ (rotIdx e) +
    if e₀.row = e.col ∧ e₀.col = e.col then 1 else 0

/-- **The linear part of the change of target is `κ ⊗ I_h`.** -/
theorem linPart_rotChange {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) (h : ℕ)
    (e : LowerPos n) (a b : Fin h) (e₀ : LowerPos n) (α β : Fin h) :
    linPart (rotChange T h) (e, a, b) (e₀, α, β) =
      rotKappa T e e₀ * (if a = α ∧ b = β then 1 else 0) := by
  have hne := rotSq_inv_ne_zero hT e.row.rev (rotIdx e)
  have hcf : ∀ c, constantCoeff ((rotPert T h e.row.rev)⁻¹ (a, Fin.last _) (c, rotIdx e)) =
      (rotSq T e.row.rev)⁻¹ (Fin.last _) (rotIdx e) * (1 : Matrix (Fin h) (Fin h) K) a c :=
    fun c => constantCoeff_inv_blockPert (rotSq_det_ne_zero hT e.row.rev)
      (borderBlk_const (varBlk_const h) _ _) (isUnit_rotPert hT h e.row.rev) _ _
  have hcg : ∀ c, constantCoeff (varBlk (K := K) h e.col e.col c b) =
      (1 : Matrix (Fin h) (Fin h) K) c b := fun c => by
    rw [← Matrix.map_apply (f := constantCoeff), varBlk_const]
  have h1 : linCoeff (e₀, α, β)
      ((1 : Matrix (Fin h) (Fin h) (MvPowerSeries (LowerPos n × Fin h × Fin h) K)) a b) = 0 := by
    rw [Matrix.one_apply]; split_ifs
    · exact linCoeff_one _
    · exact map_zero _
  change linCoeff (e₀, α, β) (rotChange T h (e, a, b)) = _
  rw [rotChange, linCoeff_sub, h1, sub_zero, linCoeff_sum]
  simp only [mul_assoc, linCoeff_C_mul]
  simp only [linCoeff_mul, hcf, hcg, linCoeff_rotPert_inv hT, linCoeff_varBlk, Matrix.one_apply,
    mul_add, sum_add_distrib]
  rw [sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp),
    sum_eq_single b (fun c _ hc => by simp [hc]) (by simp), rotKappa]
  simp only [↓reduceIte, mul_one]
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  by_cases hab : a = α ∧ b = β
  · obtain ⟨rfl, rfl⟩ := hab
    by_cases hd : e₀.row = e.col ∧ e₀.col = e.col
    · simp only [hd, and_self, ↓reduceIte, mul_one]; ring
    · simp only [hd, ↓reduceIte, and_self, mul_one, add_zero]
      rw [ite_eq_right (fun h => hd ⟨h.1, h.2.1⟩)]
      ring
  · rw [ite_eq_right hab, mul_zero, mul_zero, add_zero, mul_zero]
    rw [ite_eq_right (fun h => hab h.2.2)]

/-- **The exponent matrix of the rotation values**: the exponent of the position `e₀` of `g` in
the entry `e` of `R(g)`. With `r = n - 1 - e.row` and `x = e.row - e.col`: the increasing matching
of the cofactor (rows `r + x.succAbove y`, columns `y < n - 1 - r`), minus that of the bordered
square (rows `r + 1 + y`), plus the diagonal entry `g_{jj}` of `D_g`, `j = e.col`. -/
noncomputable def rotExp (e e₀ : LowerPos n) : ℤ :=
  (∑ y : Fin (n - 1 - e.row.rev.val),
      if e₀.row = rowsFrom e.row.rev (rot_hk _) ((rotIdx e).succAbove y) ∧
        e₀.col = colsTo (rot_lt e.row.rev) y.castSucc then 1 else 0) -
    (∑ y : Fin (n - 1 - e.row.rev.val),
      if e₀.row = rowsFrom e.row.rev (rot_hk _) y.succ ∧
        e₀.col = colsTo (rot_lt e.row.rev) y.castSucc then 1 else 0) +
    if e₀.row = e.col ∧ e₀.col = e.col then 1 else 0

/-- **The reduced derivative of the change of target is the exponent matrix of the rotation
values.** -/
theorem rotKappa_sub_rotExp {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    (e e₀ : LowerPos n) : 0 < v (rotKappa T e e₀ - (rotExp e e₀ : K)) := by
  have key := border_linCoeff_rel (σ := LowerPos n × Fin 1 × Fin 1) hT e.row.rev
    (rot_hk e.row.rev) (varBlk_mem 1) (varBlk_const 1) (rotIdx e) (e₀, 0, 0)
  rw [linCoeff_C_mul] at key
  have e1 := linCoeff_rotPert_inv hT 1 e.row.rev e₀ 0 0 0 0 (rotIdx e)
  rw [rotPert, rotSq] at e1
  rw [e1] at key
  simp only [linCoeff_varBlk, and_true, and_self, ↓reduceIte, mul_one] at key
  have e2 : rotKappa T e e₀ - (rotExp e e₀ : K) =
      ((borderSq T (rowsFrom e.row.rev (rot_hk e.row.rev)) (colsTo (rot_lt _)))⁻¹ (Fin.last _)
          (rotIdx e))⁻¹ * borderLin T e.row.rev e₀ (rotIdx e) -
        ((∑ y : Fin (n - 1 - e.row.rev.val),
            if e₀.row = rowsFrom e.row.rev (rot_hk _) ((rotIdx e).succAbove y) ∧
              e₀.col = colsTo (rot_lt e.row.rev) y.castSucc then (1 : K) else 0) -
          ∑ y : Fin (n - 1 - e.row.rev.val),
            if e₀.row = rowsFrom e.row.rev (rot_hk _) y.succ ∧
              e₀.col = colsTo (rot_lt e.row.rev) y.castSucc then (1 : K) else 0) := by
    rw [rotKappa, rotExp, rotSq]
    push_cast
    ring
  rw [e2]
  exact key

end Counting
