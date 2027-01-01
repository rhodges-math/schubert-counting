module

public import SchubertCounting.Paper.CountingPerturbCyclicRot
public import SchubertCounting.Paper.CountingPerturbCyclicRow
public import SchubertCounting.Paper.CountingPerturbCyclic
public import SchubertCounting.Paper.CountingPerturbThirdFlagRow
public import SchubertCounting.Paper.CountingPerturbFactor

/-! # The relative change of target `R(g)` is integral

To control the Taylor series, border the corner of size `n-r` by row `r` in its first `n-r`
positions and a final column zero except for a last entry one. The bottom row of the inverse
contains the required entries of `U⁻¹`, and the block matching rule gives integral relative
coefficients. The diagonal `D_g` is read directly, and the inverse corner computation gives
integrality for `τ`.

The target `g` is perturbed blockwise, `g̃ = pertTarget g B` (`B` integral with constant term
`I_h`), and `W̃`, `W` are block, resp. scalar, upper unitriangular matrices killing the corners
(`(W̃ g̃)_{rc} = 0` for `c + r + 1 < n`; for `W̃ = Ũ⁻¹` this is `invU_mul_eq_zero`).
* `borderBlk`: the blocks of the perturbed bordered square (`I_h` in the border column);
* `invU_row_blockPert`: row `r` of `W̃` on the rows `r, …, n-1` solves the perturbed bordered
  system;
* **`invU_pert_integral`**: `W_{rs} ≠ 0` and `W̃_{rs} / W_{rs}` is integral for `r ≤ s`;
* **`rotTarget_pert_integral`**: every lower entry of `R(g̃) = P_{w₀} W̃ P_{w₀} D_{g̃}` is integral
  relative to `R(g)`; **`diag_pert_rel`**: `D_{g̃}` relative to `D_g` is `B`;
* **`rotation_integral`**: with the factorization of the perturbed target (`exists_tau_pert`),
  `R(g̃)` and `τ̃` are integral relative to `R(g)` and `τ`.
-/

@[expose] public section

namespace Counting

open Finset Equiv MvPowerSeries

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n k h : ℕ}

/-- The blocks of the perturbed bordered square: `I_h` in the border column. -/
noncomputable def borderBlk (B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K))
    (R cs : Fin (k + 1) → Fin n) (x y : Fin (k + 1)) :
    Matrix (Fin h) (Fin h) (MvPowerSeries σ K) :=
  if y = Fin.last k then 1 else B (R x) (cs y)

/-- The blocks of the perturbed bordered square are integral. -/
theorem borderBlk_mem {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (R cs : Fin (k + 1) → Fin n) (x y a b) :
    borderBlk B R cs x y a b ∈ intSeries v σ := by
  unfold borderBlk
  split_ifs
  · rw [Matrix.one_apply]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  · exact hB _ _ a b

/-- The blocks of the perturbed bordered square have constant term `I_h`. -/
theorem borderBlk_const {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB0 : ∀ r c, (B r c).map constantCoeff = 1) (R cs : Fin (k + 1) → Fin n) (x y) :
    (borderBlk B R cs x y).map constantCoeff = 1 := by
  unfold borderBlk
  split_ifs
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact hB0 _ _

/-- The increasing matching of the bordered square is finite. -/
theorem border_matchCost {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) (r : Fin n)
    (hk : r.val + k + 1 = n) :
    ∃ ρ : Perm (Fin (k + 1)),
      matchCost v (borderSq T (rowsFrom r hk) (colsTo (by omega))) ρ ≠ ⊤ := by
  refine ⟨incPerm 0, ?_⟩
  rw [matchCost, Fin.sum_univ_castSucc, incPerm_last]
  simp only [incPerm_castSucc, borderSq, Fin.castSucc_ne_last, ↓reduceIte,
    AddValuation.map_one, add_zero]
  exact sum_val_ne_top _ fun y _ => border_av hT r hk 0 y

/-- **Row `r` of `W̃` solves the perturbed bordered system.** -/
theorem invU_row_blockPert {T : Matrix (Fin n) (Fin n) K}
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    {W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))}
    (hW : IsUpperUni W) (r : Fin n) (hk : r.val + k + 1 = n)
    (hWg : ∀ c : Fin n, c.val < k → (W * pertTarget T B) r c = 0) :
    (Matrix.of fun a (y : Fin h × Fin (k + 1)) => W r (rowsFrom r hk y.2) a y.1) *
        blockPert (borderSq T (rowsFrom r hk) (colsTo (by omega)))
          (borderBlk B (rowsFrom r hk) (colsTo (by omega))) =
      Matrix.of fun a y => if y = (a, Fin.last k) then 1 else 0 := by
  classical
  set R := rowsFrom r hk
  set cs : Fin (k + 1) → Fin n := colsTo (by omega)
  have hR : StrictMono R := rowsFrom_strictMono r hk
  refine Matrix.ext fun a by' => ?_
  obtain ⟨b, y⟩ := by'
  simp only [Matrix.mul_apply, Matrix.of_apply, blockPert, borderBlk, borderSq,
    Fintype.sum_prod_type]
  by_cases hy : y = Fin.last k
  · subst hy
    simp only [↓reduceIte, Prod.mk.injEq, and_true]
    rw [sum_comm, sum_eq_single 0]
    · have hR0 : R 0 = r := Fin.ext (by simp [R, rowsFrom])
      simp only [↓reduceIte, map_one, one_mul, hR0, hW.2 r, Matrix.one_apply]
      simp [eq_comm]
    · intro x _ hx; simp [hx]
    · simp
  · simp only [hy, ↓reduceIte, Prod.mk.injEq, and_false]
    have hyk : (cs y).val < k := by
      have := Fin.val_lt_last hy
      simp only [cs, colsTo]; omega
    have h0 := congrFun (congrFun (hWg (cs y) hyk) a) b
    rw [Matrix.mul_apply, Matrix.zero_apply] at h0
    have hsub : ∑ c, (W r c * pertTarget T B c (cs y)) a b =
        ∑ x, (W r (R x) * pertTarget T B (R x) (cs y)) a b := by
      rw [← sum_subset (subset_univ (univ.image R)) fun z _ hz => ?_,
        sum_image fun a _ b _ h => hR.injective h]
      have hzr : z < r := by
        by_contra hzr
        refine hz (mem_image.2 ⟨⟨z.val - r.val, by omega⟩, mem_univ _, Fin.ext ?_⟩)
        simp only [R, rowsFrom, Fin.lt_def, not_lt] at hzr ⊢
        omega
      simp [hW.1 r z hzr]
    rw [sum_comm, ← h0, Matrix.sum_apply, hsub]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun c _ => ?_
    simp only [pertTarget, Matrix.smul_apply, smul_eq_mul]

/-- **The entries of `Ũ⁻¹`.** For `r ≤ s`, `W_{rs} ≠ 0` and `W̃_{rs}` is integral relative to
`W_{rs}`. -/
theorem invU_pert_integral {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (hB0 : ∀ r c, (B r c).map constantCoeff = 1)
    {W₀ : Matrix (Fin n) (Fin n) K} (hW₀ : IsUpperUni W₀)
    (hW₀g : ∀ r c : Fin n, c.val + r.val + 1 < n → (W₀ * T) r c = 0)
    {W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))} (hW : IsUpperUni W)
    (hWg : ∀ r c : Fin n, c.val + r.val + 1 < n → (W * pertTarget T B) r c = 0)
    {r s : Fin n} (hrs : r ≤ s) (a b : Fin h) :
    W₀ r s ≠ 0 ∧ C (W₀ r s)⁻¹ * W r s a b ∈ intSeries v σ := by
  have hrs' := Fin.le_def.1 hrs
  have hk : r.val + (n - 1 - r.val) + 1 = n := by omega
  set x : Fin (n - 1 - r.val + 1) := ⟨s.val - r.val, by omega⟩
  have hRx : rowsFrom r hk x = s := Fin.ext (by simp only [rowsFrom, x]; omega)
  have hne := (val_invU_row hT r hk (fun z hz => hW₀.1 r z hz) (hW₀.2 r)
    (fun c hc => hW₀g r c (by omega)) x).1
  have heq := invU_row_eq r hk (border_det_ne_zero hT r hk) (fun z hz => hW₀.1 r z hz)
    (hW₀.2 r) (fun c hc => hW₀g r c (by omega)) x
  rw [hRx] at hne heq
  refine ⟨hne, ?_⟩
  have hX := invU_row_blockPert hW r hk (fun c hc => hWg r c (by omega))
  have := (border_row_integral hT (rowsFrom_strictMono r hk) (colsTo_strictMono (by omega))
    (border_matchCost hT r hk) (borderBlk_mem hB _ _) (borderBlk_const hB0 _ _) hX a b x).2
    (heq ▸ hne)
  rw [← heq] at this
  simpa only [Matrix.of_apply, hRx] using this

/-- **`D_g` is read directly**: the diagonal of the perturbed target relative to `D_g`. -/
theorem diag_pert_rel {T : Matrix (Fin n) (Fin n) K}
    (B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) {k : Fin n}
    (hk : T k k ≠ 0) (a b : Fin h) :
    C (T k k)⁻¹ * pertTarget T B k k a b = B k k a b := by
  rw [pertTarget, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk,
    map_one, one_mul]

/-- **The relative change of target is integral**: every lower entry of
`R(g̃) = P_{w₀} W̃ P_{w₀} D_{g̃}` is integral relative to the entry `W_{i'j'} g_{jj}` of `R(g)`
(`i' = n-1-i`). -/
theorem rotTarget_pert_integral {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (hB0 : ∀ r c, (B r c).map constantCoeff = 1)
    {W₀ : Matrix (Fin n) (Fin n) K} (hW₀ : IsUpperUni W₀)
    (hW₀g : ∀ r c : Fin n, c.val + r.val + 1 < n → (W₀ * T) r c = 0)
    {W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K))} (hW : IsUpperUni W)
    (hWg : ∀ r c : Fin n, c.val + r.val + 1 < n → (W * pertTarget T B) r c = 0)
    {i j : Fin n} (hji : j ≤ i) (a b : Fin h) :
    rotTarget W₀ (Matrix.diagonal fun k => T k k) i j ≠ 0 ∧
      C (rotTarget W₀ (Matrix.diagonal fun k => T k k) i j)⁻¹ *
        rotTarget W (Matrix.diagonal fun k => pertTarget T B k k) i j a b ∈ intSeries v σ := by
  rw [rotTarget_apply fun r c h => Matrix.diagonal_apply_ne _ h,
    rotTarget_apply fun r c h => Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq]
  have hrev : i.rev ≤ j.rev := Fin.rev_le_rev.2 hji
  have hint := fun a c => (invU_pert_integral hT hB hB0 hW₀ hW₀g hW hWg hrev a c).2
  have hne := (invU_pert_integral hT hB hB0 hW₀ hW₀g hW hWg hrev a b).1
  have hTj : T j j ≠ 0 := hT.ne_zero j j le_rfl
  refine ⟨mul_ne_zero hne hTj, ?_⟩
  rw [Matrix.mul_apply, mul_sum]
  refine Subring.sum_mem _ fun c _ => ?_
  have e : C (W₀ i.rev j.rev * T j j)⁻¹ * (W i.rev j.rev a c * pertTarget T B j j c b) =
      (C (W₀ i.rev j.rev)⁻¹ * W i.rev j.rev a c) * (C (T j j)⁻¹ * pertTarget T B j j c b) := by
    rw [mul_inv, map_mul]; ring
  rw [e, diag_pert_rel B hTj]
  exact Subring.mul_mem _ (hint a c) (hB j j c b)

/-- **Integrality of the change of target, `D_g` and `τ`.** For the block factorization
`g̃ = Ũ P_{w₀} τ̃ Ṽ` of the perturbed target and `W̃ = Ũ⁻¹`, the rotated target `R(g̃)` is
integral relative to `R(g)` entrywise, and `τ̃` relative to `τ`. -/
theorem rotation_integral {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {B : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ r c a b, B r c a b ∈ intSeries v σ) (hB0 : ∀ r c, (B r c).map constantCoeff = 1)
    {U₀ τ₀ V₀ W₀ : Matrix (Fin n) (Fin n) K} (hU₀ : IsUpperUni U₀) (hτ₀ : IsDiagUnit τ₀)
    (hV₀ : IsUpperUni V₀) (hT₀ : T = U₀ * permBlock Fin.revPerm * τ₀ * V₀)
    (hW₀ : IsUpperUni W₀) (hW₀U : W₀ * U₀ = 1) :
    ∃ U τ V W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)),
      IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      pertTarget T B = U * permBlock Fin.revPerm * τ * V ∧
      IsUpperUni W ∧ W * U = 1 ∧ U * W = 1 ∧
      (∀ i j : Fin n, j ≤ i → ∀ a b : Fin h,
        rotTarget W₀ (Matrix.diagonal fun k => T k k) i j ≠ 0 ∧
        C (rotTarget W₀ (Matrix.diagonal fun k => T k k) i j)⁻¹ *
          rotTarget W (Matrix.diagonal fun k => pertTarget T B k k) i j a b ∈ intSeries v σ) ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n) (a b : Fin h),
        C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩) * (τ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ a b ∈
          intSeries v σ ∧
        C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * τ ⟨k, by omega⟩ ⟨k, by omega⟩ a b ∈
          intSeries v σ := by
  obtain ⟨U, τ, V, hU, hτ, hV, hG, htau⟩ := exists_tau_pert hT hB hB0 hU₀ hτ₀ hV₀ hT₀
  obtain ⟨W, hW, hWU, hUW⟩ := hU.exists_inv_uni
  exact ⟨U, τ, V, W, hU, hτ, hV, hG, hW, hWU, hUW, fun i j hji a b =>
    rotTarget_pert_integral hT hB hB0 hW₀ (fun r c hc => invU_mul_eq_zero hτ₀ hV₀ hT₀ hW₀U r c hc)
      hW (fun r c hc => invU_mul_eq_zero hτ hV hG hWU r c hc) hji a b, htau⟩

end Counting
