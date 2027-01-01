module

public import SchubertCounting.Paper.CountingPerturbCyclicLog
public import SchubertCounting.Paper.CountingPerturbCyclicPert

/-! # The least matchings of the bordered square

Every minor of the bordered square with a matching has a unique least one. The two minors giving
the rotation values are the bordered square `N` itself (`det N = adj N (last, 0)`) and the
cofactors deleting the last column and a row `x`; their least matchings are the increasing
ones `incPerm 0` and `incPerm x` (`border_least_on`). As matchings of square matrices:
* **`isUniqueLeast_border_inc`**: `incPerm 0` is the unique least matching of `N`;
* **`isUniqueLeast_border_row`**: `incPerm x` is the unique least matching of `N` with the row `x`
  replaced by the unit row at the last column (whose determinant is `adj N (last, x)`);
* **`border_linCoeff_rel`**: for a scalar perturbation (`h = 1`) of the target by integral
  entries `B` with constant term `1`, the linear coefficient of the relative entry
  `Ñ⁻¹(last, x) / N⁻¹(last, x)` (the relative entry of `U⁻¹`) reduces to
  `∑_{y<k} [s] B_{r + x.succAbove y, y} - ∑_{y<k} [s] B_{r + 1 + y, y}`: logarithmic
  differentiation of the two increasing matchings.
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries Equiv LinearOrderedAddCommGroupWithTop

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n k : ℕ}

/-- **The increasing matching is the unique least matching of the cofactor deleting the last
column and the row `x`.** -/
theorem border_least_on {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {R cs : Fin (k + 1) → Fin n} (hR : StrictMono R) (hc : StrictMono cs) (x : Fin (k + 1))
    (hav : ∀ y : Fin k, T (R (x.succAbove y)) (cs y.castSucc) ≠ 0) :
    costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) (incPerm x) ≠ ⊤ ∧
      ∀ π : Perm (Fin (k + 1)), π (Fin.last k) = x → π ≠ incPerm x →
        costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) (incPerm x) <
          costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) π := by
  classical
  set S := (univ : Finset (Fin (k + 1))).erase (Fin.last k)
  have hS : Fin.last k ∉ S := notMem_erase _ _
  have hσ : costOn v (T.submatrix R cs) S (incPerm x) =
      ∑ y : Fin k, v (T (R (x.succAbove y)) (cs y.castSucc)) := by
    rw [costOn, sum_erase_last]
    simp only [Matrix.submatrix_apply, incPerm_castSucc]
  have hfin : costOn v (T.submatrix R cs) S (incPerm x) ≠ ⊤ := by
    rw [hσ]; exact sum_val_ne_top _ fun y _ => hav y
  have hoff : ∀ ρ : Perm (Fin (k + 1)), (∀ a ∉ S, ρ a = incPerm x a) ↔
      ρ (Fin.last k) = x := by
    intro ρ
    constructor
    · intro h; rw [h _ hS, incPerm_last]
    · intro h a ha
      have : a = Fin.last k := by simpa [S] using ha
      rw [this, h, incPerm_last]
  obtain ⟨ρm, hag, hmfin, hlt⟩ := exists_uniqueLeast_on hT hR hc S (incPerm x)
    ⟨incPerm x, fun _ _ => rfl, hfin⟩
  have hm := strictMonoOn_of_least hT hR hc hag hmfin hlt
  have heq : ρm = incPerm x := eq_of_strictMonoOn hag hm (incPerm_strictMonoOn x)
  rw [heq] at hlt
  exact ⟨hfin, fun π hπ hne => hlt π ((hoff π).2 hπ) hne⟩

/-- **`incPerm 0` is the unique least matching of the bordered square.** -/
theorem isUniqueLeast_border_inc {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    (r : Fin n) (hk : r.val + k + 1 = n) :
    IsUniqueLeast v (borderSq T (rowsFrom r hk) (colsTo (by omega))) (incPerm 0) := by
  classical
  set R := rowsFrom r hk
  set cs : Fin (k + 1) → Fin n := colsTo (by omega)
  have hS : Fin.last k ∉ (univ : Finset (Fin (k + 1))).erase (Fin.last k) := notMem_erase _ _
  have hm : ∀ σ : Perm (Fin (k + 1)), matchCost v (borderSq T R cs) σ =
      (if σ (Fin.last k) = 0 then 0 else ⊤) +
        costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) σ := fun σ => by
    rw [← costOn_border_insert T R cs hS, ← univ_eq_insert_last]; rfl
  obtain ⟨hfin, hlt⟩ := border_least_on hT (rowsFrom_strictMono r hk)
    (colsTo_strictMono (by omega)) 0 (border_av hT r hk 0)
  refine ⟨?_, fun σ hne => ?_⟩
  · rw [hm, incPerm_last, ite_eq_left rfl, zero_add]; exact hfin
  · rw [hm, hm, incPerm_last, ite_eq_left rfl, zero_add]
    by_cases h0 : σ (Fin.last k) = 0
    · rw [ite_eq_left h0, zero_add]; exact hlt σ h0 hne
    · rw [ite_eq_right h0, top_add]; exact lt_top_iff_ne_top.2 hfin

/-- The matchings of the bordered square with the row `x` replaced by the unit row at the last
column: a matching not sending the last column to `x` uses a zero entry of the row `x`. -/
theorem matchCost_border_row (T : Matrix (Fin n) (Fin n) K) (R cs : Fin (k + 1) → Fin n)
    (x : Fin (k + 1)) (π : Perm (Fin (k + 1))) :
    matchCost v ((borderSq T R cs).updateRow x (Pi.single (Fin.last k) 1)) π =
      (if π (Fin.last k) = x then 0 else ⊤) +
        costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) π := by
  classical
  by_cases hx : π (Fin.last k) = x
  · rw [ite_eq_left hx, zero_add, matchCost, ← add_sum_erase _ _ (mem_univ (Fin.last k)), hx,
      Matrix.updateRow_self, Pi.single_eq_same, AddValuation.map_one, zero_add, costOn]
    refine sum_congr rfl fun z hz => ?_
    have hzl : z ≠ Fin.last k := ne_of_mem_erase hz
    have hπz : π z ≠ x := fun e => hzl (π.injective (e.trans hx.symm))
    rw [Matrix.updateRow_ne hπz]
    simp [borderSq, hzl]
  · rw [ite_eq_right hx, top_add, matchCost]
    have hz : π.symm x ≠ Fin.last k := fun e => hx (by rw [← e, apply_symm_apply])
    rw [← add_sum_erase _ _ (mem_univ (π.symm x)), apply_symm_apply, Matrix.updateRow_self,
      Pi.single_eq_of_ne hz, AddValuation.map_zero, top_add]

/-- **`incPerm x` is the unique least matching of the cofactor matrix**: the bordered square
with the row `x` replaced by the unit row at the last column. -/
theorem isUniqueLeast_border_row {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    (r : Fin n) (hk : r.val + k + 1 = n) (x : Fin (k + 1)) :
    IsUniqueLeast v ((borderSq T (rowsFrom r hk) (colsTo (by omega))).updateRow x
      (Pi.single (Fin.last k) 1)) (incPerm x) := by
  obtain ⟨hfin, hlt⟩ := border_least_on hT (rowsFrom_strictMono r hk)
    (colsTo_strictMono (by omega)) x (border_av hT r hk x)
  refine ⟨?_, fun σ hne => ?_⟩
  · rw [matchCost_border_row, incPerm_last, ite_eq_left rfl, zero_add]; exact hfin
  · rw [matchCost_border_row, matchCost_border_row, incPerm_last, ite_eq_left rfl, zero_add]
    by_cases h0 : σ (Fin.last k) = x
    · rw [ite_eq_left h0, zero_add]; exact hlt σ h0 hne
    · rw [ite_eq_right h0, top_add]; exact lt_top_iff_ne_top.2 hfin

/-- **Logarithmic differentiation of the rows of `U⁻¹`** (`h = 1`). For a scalar perturbation
`B` of the target (integral, constant term `1`), the linear coefficient of the relative entry
`Ñ⁻¹(last, x) / N⁻¹(last, x)` of the perturbed bordered square of row `r` reduces to
`∑_{y<k} [s] B_{r + x.succAbove y, y} - ∑_{y<k} [s] B_{r + 1 + y, y}`. -/
theorem border_linCoeff_rel {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    (r : Fin n) (hk : r.val + k + 1 = n)
    {B : Fin n → Fin n → Matrix (Fin 1) (Fin 1) (MvPowerSeries σ K)}
    (hB : ∀ i j a b, B i j a b ∈ intSeries v σ) (hB0 : ∀ i j, (B i j).map constantCoeff = 1)
    (x : Fin (k + 1)) (s : σ) :
    0 < v (linCoeff s (C ((borderSq T (rowsFrom r hk) (colsTo (by omega)))⁻¹ (Fin.last k) x)⁻¹ *
        (blockPert (borderSq T (rowsFrom r hk) (colsTo (by omega)))
          (borderBlk B (rowsFrom r hk) (colsTo (by omega))))⁻¹ (0, Fin.last k) (0, x)) -
      (∑ y : Fin k, linCoeff s (B (rowsFrom r hk (x.succAbove y))
          (colsTo (by omega) y.castSucc) 0 0) -
        ∑ y : Fin k,
            linCoeff s (B (rowsFrom r hk y.succ) (colsTo (by omega) y.castSucc) 0 0))) := by
  have key := linCoeff_inv_rel (isUniqueLeast_border_inc hT r hk)
    (isUniqueLeast_border_row hT r hk x)
    (borderBlk_mem hB (rowsFrom r hk) (colsTo (by omega)))
    (borderBlk_const hB0 (rowsFrom r hk) (colsTo (by omega))) s
  have e1 : ∀ (z : Fin (k + 1)), (if incPerm x z = x then 1 else
      borderBlk B (rowsFrom r hk) (colsTo (by omega)) (incPerm x z) z) 0 0 =
        if z = Fin.last k then 1 else
          B (rowsFrom r hk (incPerm x z)) (colsTo (by omega) z) 0 0 := by
    intro z
    by_cases hz : z = Fin.last k
    · subst hz; simp
    · have : incPerm x z ≠ x := fun e => hz ((incPerm x).injective (e.trans (incPerm_last x).symm))
      simp [this, hz, borderBlk]
  have e2 : ∀ (z : Fin (k + 1)),
      borderBlk B (rowsFrom r hk) (colsTo (by omega)) (incPerm 0 z) z 0 0 =
        if z = Fin.last k then 1 else
          B (rowsFrom r hk (incPerm 0 z)) (colsTo (by omega) z) 0 0 := by
    intro z
    by_cases hz : z = Fin.last k
    · subst hz; simp [borderBlk]
    · simp [hz, borderBlk]
  simp only [e1, e2] at key
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at key
  simp only [Fin.castSucc_ne_last, ↓reduceIte, incPerm_castSucc, Fin.succAbove_zero,
    linCoeff_one, add_zero] at key
  exact key

end Counting
