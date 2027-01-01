module

public import SchubertCounting.Paper.CountingPerturbCyclicRow

/-! # The rotation values of the rotated target

For `1 ≤ r ≤ s ≤ n` put `ρ_rs = ν R(g)_{n+1-r,n+1-s}`. Row `r` of `U⁻¹` kills the first `n-r`
columns of `g`. Up to sign its entry at `s` is the ratio of the minors in those columns with row
sets `{r,…,n} ∖ {s}` and `{r+1,…,n}`, respectively. Both have increasing least matchings.
Comparing their costs gives the rotation values `ρ_rs`.

Indices are zero-based: row `r` of `W = U⁻¹` kills the first `k = n-1-r` columns of `g`. The two
minors are the cofactors of the bordered square `N = borderSq g R cs` (rows `R x = r + x`,
columns `cs y = y`) deleting its last column and the row `x`, resp. the row `0`
(`det N = adj N (last, 0)`), and `W_{r, r+x} = N⁻¹(last, x)`.
* `incPerm x`: the increasing matching of the cofactor deleting row `x` (column `y < k` to row
  `x.succAbove y`);
* `strictMonoOn_of_least`: a least matching with prescribed values off `S` is increasing on `S`
  (exchange of an inverted pair, `swap_lt`);
* **`val_adj_border`**: the value of that cofactor is the cost of its increasing matching;
* **`val_invU_row`**: `ν W_{r,r+x} + ∑_{y<k} ν g_{r+1+y, y} = ∑_{y<k} ν g_{r + x.succAbove y, y}`.
-/

@[expose] public section

namespace Counting

open Finset Equiv LinearOrderedAddCommGroupWithTop

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n k : ℕ}

/-- The increasing matching of the cofactor deleting the last column and the row `x`: the last
column goes to `x`, the column `y` to the row `x.succAbove y`. -/
def incPerm (x : Fin (k + 1)) : Perm (Fin (k + 1)) :=
  (finSuccEquiv' (Fin.last k)).trans (finSuccEquiv' x).symm

/-- The increasing matching sends the last column to the row `x`. -/
@[simp] theorem incPerm_last (x : Fin (k + 1)) : incPerm x (Fin.last k) = x := by
  simp [incPerm, finSuccEquiv'_at, finSuccEquiv'_symm_none]

/-- The increasing matching sends the column `y` to the row `x.succAbove y`. -/
@[simp] theorem incPerm_castSucc (x : Fin (k + 1)) (y : Fin k) :
    incPerm x y.castSucc = x.succAbove y := by
  simp [incPerm, finSuccEquiv'_last_apply_castSucc, finSuccEquiv'_symm_some]

/-- The increasing matching is strictly increasing off the last column. -/
theorem incPerm_strictMonoOn (x : Fin (k + 1)) :
    StrictMonoOn (incPerm x) ((univ : Finset (Fin (k + 1))).erase (Fin.last k) : Set _) := by
  intro a ha b hb hab
  have ha' : a ≠ Fin.last k := (mem_erase.1 (Finset.mem_coe.1 ha)).1
  have hb' : b ≠ Fin.last k := (mem_erase.1 (Finset.mem_coe.1 hb)).1
  obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha'
  obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 hb'
  rw [incPerm_castSucc, incPerm_castSucc]
  exact Fin.strictMono_succAbove x (Fin.castSucc_lt_castSucc_iff.1 hab)

/-- **A least matching is increasing** on the columns where it is free. -/
theorem strictMonoOn_of_least {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {rs cs : Fin k → Fin n} (hr : StrictMono rs) (hc : StrictMono cs) {S : Finset (Fin k)}
    {ρ₀ ρm : Perm (Fin k)} (hagree : ∀ a ∉ S, ρm a = ρ₀ a)
    (hfin : costOn v (T.submatrix rs cs) S ρm ≠ ⊤)
    (hlt : ∀ ρ : Perm (Fin k), (∀ a ∉ S, ρ a = ρ₀ a) → ρ ≠ ρm →
      costOn v (T.submatrix rs cs) S ρm < costOn v (T.submatrix rs cs) S ρ) :
    StrictMonoOn ρm (S : Set (Fin k)) := by
  intro a ha b hb hab
  by_contra hn
  have hba : ρm b < ρm a := lt_of_le_of_ne (not_lt.1 hn) (fun e => hab.ne (ρm.injective e).symm)
  have h1 := swap_lt hT hr hc hfin ha hb hab hba
  have hne : ρm * swap a b ≠ ρm := by
    intro e
    have := congrArg (· a) e
    simp only [Perm.mul_apply, swap_apply_left] at this
    exact hab.ne (ρm.injective this).symm
  have hag : ∀ c ∉ S, (ρm * swap a b) c = ρ₀ c := by
    intro c hcS
    have hca : c ≠ a := fun e => hcS (e ▸ ha)
    have hcb : c ≠ b := fun e => hcS (e ▸ hb)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hca hcb, hagree c hcS]
  exact (lt_asymm h1) (hlt _ hag hne)

/-- A sum over all but the last index is a sum over `Fin k`. -/
theorem sum_erase_last {M : Type*} [AddCommMonoid M] (f : Fin (k + 1) → M) :
    ∑ a ∈ univ.erase (Fin.last k), f a = ∑ y : Fin k, f y.castSucc := by
  classical
  have e : univ.erase (Fin.last k) = univ.image (Fin.castSucc : Fin k → Fin (k + 1)) := by
    ext a
    simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
    exact ⟨fun h => Fin.exists_castSucc_eq.2 h, fun ⟨y, hy⟩ => hy ▸ Fin.castSucc_ne_last y⟩
  rw [e, sum_image fun x _ y _ h => Fin.castSucc_injective k h]

/-- A finite sum of values of nonzero elements is finite. -/
theorem sum_val_ne_top {ι : Type*} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ≠ 0) :
    ∑ i ∈ s, v (f i) ≠ ⊤ :=
  sum_induction _ (· ≠ ⊤) (fun _ _ ha hb => add_ne_top.2 ⟨ha, hb⟩) zero_ne_top
    fun i hi h0 => hf i hi ((AddValuation.top_iff v).1 h0)

/-- **The cofactor deleting the last column and the row `x` of the bordered square** has the
value of its increasing matching. -/
theorem val_adj_border {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {R cs : Fin (k + 1) → Fin n} (hR : StrictMono R) (hc : StrictMono cs) (x : Fin (k + 1))
    (hav : ∀ y : Fin k, T (R (x.succAbove y)) (cs y.castSucc) ≠ 0) :
    v ((borderSq T R cs).adjugate (Fin.last k) x) =
      ∑ y : Fin k, v (T (R (x.succAbove y)) (cs y.castSucc)) := by
  classical
  set S := (univ : Finset (Fin (k + 1))).erase (Fin.last k)
  have hS : Fin.last k ∉ S := notMem_erase _ _
  have hcost : ∀ ρ : Perm (Fin (k + 1)), minorCost v (borderSq T R cs) ρ (Fin.last k) =
      costOn v (T.submatrix R cs) S ρ := fun ρ => costOn_border T R cs hS ρ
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
  rw [adjugate_eq_sum]
  have e := (add_sum_erase (univ.filter fun π : Perm (Fin (k + 1)) => π (Fin.last k) = x)
    (fun π => (Perm.sign π : K) * ∏ y ∈ univ.erase (Fin.last k), borderSq T R cs (π y) y)
    (mem_filter.2 ⟨mem_univ (incPerm x), incPerm_last x⟩)).symm
  have h1 : v ((Perm.sign (incPerm x) : K) *
      ∏ y ∈ univ.erase (Fin.last k), borderSq T R cs (incPerm x y) y) =
      costOn v (T.submatrix R cs) S (incPerm x) := by
    rw [val_sign, val_prod_erase, hcost]
  have h2 : costOn v (T.submatrix R cs) S (incPerm x) <
      v (∑ π ∈ (univ.filter fun π : Perm (Fin (k + 1)) => π (Fin.last k) = x).erase (incPerm x),
        (Perm.sign π : K) * ∏ y ∈ univ.erase (Fin.last k), borderSq T R cs (π y) y) := by
    refine AddValuation.map_lt_sum v hfin fun π hπ => ?_
    rw [val_sign, val_prod_erase, hcost]
    have hπ' := mem_erase.1 hπ
    exact hlt π ((hoff π).2 (mem_filter.1 hπ'.2).2) hπ'.1
  rw [e, AddValuation.map_add_eq_of_lt_left v (h1 ▸ h2), h1, hσ]

/-- The rows `r, r + 1, …, r + k = n - 1`. -/
def rowsFrom (r : Fin n) (hk : r.val + k + 1 = n) (x : Fin (k + 1)) : Fin n :=
  ⟨r.val + x.val, by omega⟩

/-- The first `k + 1` columns. -/
def colsTo (hk : k < n) (y : Fin (k + 1)) : Fin n := ⟨y.val, by omega⟩

/-- `y ≤ x.succAbove y`. -/
theorem le_succAbove_val (x : Fin (k + 1)) (y : Fin k) : y.val ≤ (x.succAbove y).val := by
  rw [Fin.succAbove]; split_ifs <;> simp

/-- The rows `r, r + 1, …` of a bordered square increase. -/
theorem rowsFrom_strictMono (r : Fin n) (hk : r.val + k + 1 = n) : StrictMono (rowsFrom r hk) :=
  fun a b h => by simp only [rowsFrom, Fin.lt_def] at h ⊢; omega

/-- The columns `0, …, k - 1` of a bordered square increase. -/
theorem colsTo_strictMono (hk : k < n) : StrictMono (colsTo hk) :=
  fun a b h => by simp only [colsTo, Fin.lt_def] at h ⊢; omega

/-- The entries of a Monge target used by the increasing matchings of the cofactors are nonzero. -/
theorem border_av {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) (r : Fin n)
    (hk : r.val + k + 1 = n) (x : Fin (k + 1)) (y : Fin k) :
    T (rowsFrom r hk (x.succAbove y)) (colsTo (by omega) y.castSucc) ≠ 0 := by
  refine hT.ne_zero _ _ ?_
  have := le_succAbove_val x y
  simp only [rowsFrom, colsTo, Fin.le_def, Fin.val_castSucc]
  omega

/-- The cofactors deleting the last column of the bordered square do not vanish. -/
theorem border_adj_ne_zero {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) (r : Fin n)
    (hk : r.val + k + 1 = n) (x : Fin (k + 1)) :
    (borderSq T (rowsFrom r hk) (colsTo (by omega))).adjugate (Fin.last k) x ≠ 0 := fun h0 => by
  have := val_adj_border hT (rowsFrom_strictMono r hk) (colsTo_strictMono (by omega)) x
    (border_av hT r hk x)
  rw [h0, AddValuation.map_zero] at this
  exact sum_val_ne_top (v := v) _ (fun y _ => border_av hT r hk x y) this.symm

/-- The determinant of the bordered square is its cofactor at the last column and the first row. -/
theorem border_det_eq (T : Matrix (Fin n) (Fin n) K) (R cs : Fin (k + 1) → Fin n) :
    (borderSq T R cs).det = (borderSq T R cs).adjugate (Fin.last k) 0 := by
  rw [Matrix.det_eq_sum_mul_adjugate_col _ (Fin.last k), sum_eq_single 0]
  · simp [borderSq]
  · intro b _ hb; simp [borderSq, hb]
  · simp

/-- **The bordered square is invertible.** -/
theorem border_det_ne_zero {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T) (r : Fin n)
    (hk : r.val + k + 1 = n) : (borderSq T (rowsFrom r hk) (colsTo (by omega))).det ≠ 0 :=
  border_det_eq T _ _ ▸ border_adj_ne_zero hT r hk 0

/-- **Row `r` of `U⁻¹` is the last row of the inverse of the bordered square.** -/
theorem invU_row_eq {T W : Matrix (Fin n) (Fin n) K} (r : Fin n) (hk : r.val + k + 1 = n)
    (hdet : (borderSq T (rowsFrom r hk) (colsTo (by omega))).det ≠ 0)
    (hW0 : ∀ z : Fin n, z < r → W r z = 0) (hWr : W r r = 1)
    (hWg : ∀ c : Fin n, c.val < k → (W * T) r c = 0) (x : Fin (k + 1)) :
    W r (rowsFrom r hk x) = (borderSq T (rowsFrom r hk) (colsTo (by omega)))⁻¹ (Fin.last k) x := by
  classical
  set R := rowsFrom r hk
  set cs : Fin (k + 1) → Fin n := colsTo (by omega)
  set N := borderSq T R cs
  have hR : StrictMono R := rowsFrom_strictMono r hk
  have hv : Matrix.vecMul (fun x => W r (R x)) N = Pi.single (Fin.last k) 1 := by
    funext y
    simp only [Matrix.vecMul, dotProduct]
    by_cases hy : y = Fin.last k
    · subst hy
      have hR0 : R 0 = r := Fin.ext (by simp [R, rowsFrom])
      simp [N, borderSq, hR0, hWr]
    · have hyk : (cs y).val < k := by
        have := Fin.val_lt_last hy
        simp only [cs, colsTo]; omega
      have h0 := hWg (cs y) hyk
      rw [Matrix.mul_apply] at h0
      simp only [N, borderSq, hy, ↓reduceIte, Pi.single_eq_of_ne hy]
      rw [← h0, ← sum_image (f := fun z => W r z * T z (cs y)) (fun a _ b _ h => hR.injective h)]
      refine sum_subset (subset_univ _) fun z _ hz => ?_
      have hzr : z < r := by
        by_contra hzr
        refine hz (mem_image.2 ⟨⟨z.val - r.val, by omega⟩, mem_univ _, Fin.ext ?_⟩)
        simp only [R, rowsFrom, Fin.lt_def, not_lt] at hzr ⊢
        omega
      rw [hW0 z hzr, zero_mul]
  have e : (fun x => W r (R x)) = Matrix.vecMul (Pi.single (Fin.last k) 1) N⁻¹ := by
    rw [← hv, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.vecMul_one]
  rw [congrFun e x]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- **The rotation values: the entries of the rows of `U⁻¹`.** Let row `r` of `W` vanish before
`r`, have `W_{rr} = 1` and kill the first `k = n - 1 - r` columns of the strictly Monge target `g`.
Then `W_{r, r+x} ≠ 0` and
`ν W_{r,r+x} + ∑_{y<k} ν g_{r+1+y, y} = ∑_{y<k} ν g_{r + x.succAbove y, y}`:
the ratio of the minors on the rows `{r,…,n-1} ∖ {r+x}` and `{r+1,…,n-1}` in the first `k`
columns, both valued by their increasing matchings. -/
theorem val_invU_row {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {W : Matrix (Fin n) (Fin n) K} (r : Fin n) (hk : r.val + k + 1 = n)
    (hW0 : ∀ z : Fin n, z < r → W r z = 0) (hWr : W r r = 1)
    (hWg : ∀ c : Fin n, c.val < k → (W * T) r c = 0) (x : Fin (k + 1)) :
    W r (rowsFrom r hk x) ≠ 0 ∧
      v (W r (rowsFrom r hk x)) +
          ∑ y : Fin k, v (T (rowsFrom r hk y.succ) (colsTo (by omega) y.castSucc)) =
        ∑ y : Fin k, v (T (rowsFrom r hk (x.succAbove y)) (colsTo (by omega) y.castSucc)) := by
  set N := borderSq T (rowsFrom r hk) (colsTo (by omega))
  have hdet0 : N.det ≠ 0 := border_det_ne_zero hT r hk
  have hadj := fun x => val_adj_border hT (rowsFrom_strictMono r hk)
    (colsTo_strictMono (by omega)) x (border_av hT r hk x)
  have hinv : N⁻¹ (Fin.last k) x = N.det⁻¹ * N.adjugate (Fin.last k) x := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have hmul : W r (rowsFrom r hk x) * N.det = N.adjugate (Fin.last k) x := by
    rw [invU_row_eq r hk hdet0 hW0 hWr hWg, hinv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hdet0,
      one_mul]
  refine ⟨fun h0 => border_adj_ne_zero hT r hk x (by rw [← hmul, h0, zero_mul]), ?_⟩
  have := congrArg v hmul
  rw [AddValuation.map_mul, border_det_eq, hadj, hadj] at this
  simpa only [Fin.succAbove_zero] using this

end Counting
