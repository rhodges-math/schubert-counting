module

public import SchubertCounting.Paper.CountingPerturbMonge
public import SchubertCounting.Paper.CountingValueLatticeField

/-! # Values of the advancing pivots of a strictly Monge target -/

@[expose] public section

namespace Counting

open Matrix Finset Equiv LinearOrderedAddCommGroupWithTop

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {n s : ℕ}

/-- Any available determinant term of a Monge minor ensures that the diagonal
assignment is available and has strictly smaller value than every other term. -/
theorem isUniqueLeast_square_diag_of_matching (ν : AddValuation K (WithTop Γ))
    {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget ν T)
    {rs cs : Fin s → Fin n} (hr : StrictMono rs) (hc : StrictMono cs)
    (hMatch : ∃ τ : Perm (Fin s), matchCost ν (T.submatrix rs cs) τ ≠ ⊤) :
    IsUniqueLeast ν (T.submatrix rs cs) 1 := by
  obtain ⟨τ, hτ⟩ := hMatch
  obtain ⟨σ, _, hσ, hmin⟩ := exists_uniqueLeast_on hT hr hc univ 1
    ⟨τ, fun i hi => (hi (mem_univ i)).elim, hτ⟩
  have hMono : StrictMonoOn σ (↑(univ : Finset (Fin s)) : Set (Fin s)) := by
    intro a _ b _ hab
    by_contra hh
    have hba : σ b < σ a :=
      lt_of_le_of_ne (not_lt.mp hh) fun h => hab.ne (σ.injective h.symm)
    have hneq : σ * Equiv.swap a b ≠ σ := by
      intro h
      have he := Equiv.congr_fun h a
      rw [Perm.mul_apply, Equiv.swap_apply_left] at he
      exact hba.ne he
    exact (lt_asymm (hmin _ (fun i hi => (hi (mem_univ i)).elim) hneq))
      (swap_lt hT hr hc hσ (mem_univ a) (mem_univ b) hab hba)
  have hId : σ = 1 := eq_of_strictMonoOn
    (fun i hi => (hi (mem_univ i)).elim) hMono (fun _ _ _ _ h => h)
  subst σ
  exact ⟨hσ, fun ρ hρ => hmin ρ (fun i hi => (hi (mem_univ i)).elim) hρ⟩

/-- In an ordered square of a strictly Monge target with an available diagonal,
the diagonal assignment is the unique least matching. -/
theorem isUniqueLeast_square_diagonal (ν : AddValuation K (WithTop Γ))
    {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget ν T)
    {rs cs : Fin s → Fin n} (hr : StrictMono rs) (hc : StrictMono cs)
    (hav : ∀ i, cs i ≤ rs i) : IsUniqueLeast ν (T.submatrix rs cs) 1 := by
  refine isUniqueLeast_square_diag_of_matching ν hT hr hc ⟨1, ?_⟩
  unfold matchCost
  apply sum_induction _ (· ≠ ⊤) (fun a b ha hb => add_ne_top.mpr ⟨ha, hb⟩) zero_ne_top
  intro i _
  exact ν.ne_top_iff.mpr (hT.ne_zero _ _ (hav i))

/-- Every nonzero minor of the Monge target has the diagonal product as its
unique least term. Its determinant has precisely that valuation. -/
theorem monge_minor_unique_diagonal (ν : AddValuation K (WithTop Γ))
    {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget ν T)
    {rs cs : Fin s → Fin n} (hr : StrictMono rs) (hc : StrictMono cs)
    (hD : (T.submatrix rs cs).det ≠ 0) :
    IsUniqueLeast ν (T.submatrix rs cs) 1 ∧
      ν (T.submatrix rs cs).det = ∑ i, ν (T (rs i) (cs i)) := by
  let M := T.submatrix rs cs
  have hEx : ∃ τ : Perm (Fin s), matchCost ν M τ ≠ ⊤ := by
    by_contra! hn
    apply hD
    change M.det = 0
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro τ _
    have hv := (val_prod_eq_sum (v := ν) M τ).trans (hn τ)
    have hz : ∏ j, M (τ j) j = 0 :=
      not_ne_iff.mp (fun h => (ν.ne_top_iff.mpr h) hv)
    rw [hz, mul_zero]
  have hMin := isUniqueLeast_square_diag_of_matching ν hT hr hc hEx
  exact ⟨hMin, (val_det_sub_lt hMin).2⟩

/-- Rows of the square ending at `e`, in increasing order. -/
def cornerPivotRow (e : LowerPos n) (i : Fin (e.col.val + 1)) : Fin n :=
  ⟨e.row.val - e.col.val + i.val, by
    have h : e.col.val ≤ e.row.val := e.col_le_row
    have hr := e.row.isLt
    have hi := i.isLt
    omega⟩

/-- The columns of the square are the first `e.col.val + 1` columns. -/
def cornerPivotCol (e : LowerPos n) (i : Fin (e.col.val + 1)) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt e.col.isLt⟩

/-- The rows of the corner square increase. -/
theorem cornerPivotRow_strictMono (e : LowerPos n) : StrictMono (cornerPivotRow e) :=
  fun _ _ hij => Nat.add_lt_add_left hij _

/-- The columns of the corner square increase. -/
theorem cornerPivotCol_strictMono (e : LowerPos n) : StrictMono (cornerPivotCol e) :=
  fun _ _ hij => hij

/-- Each pivot of the corner square lies on or below the diagonal. -/
theorem cornerPivotCol_le_row (e : LowerPos n) (i : Fin (e.col.val + 1)) :
    cornerPivotCol e i ≤ cornerPivotRow e i :=
  Nat.le_add_left _ _

/-- The last row of the corner square is the row of `e`. -/
@[simp]
theorem cornerPivotRow_last (e : LowerPos n) : cornerPivotRow e (Fin.last _) = e.row := by
  apply Fin.ext
  exact Nat.sub_add_cancel e.col_le_row

/-- The last column of the corner square is the column of `e`. -/
@[simp]
theorem cornerPivotCol_last (e : LowerPos n) : cornerPivotCol e (Fin.last _) = e.col := rfl

/-- Removing the advancing bottom row leaves only earlier rows of the target. -/
theorem cornerPivotRow_castSucc_lt (e : LowerPos n) (i : Fin e.col.val) :
    cornerPivotRow e i.castSucc < e.row := by
  change e.row.val - e.col.val + i.val < e.row.val
  have hi := i.isLt
  have he : e.col.val ≤ e.row.val := e.col_le_row
  omega

/-- Columns of the square other than the last precede the advancing entry. -/
theorem cornerPivotCol_castSucc_lt (e : LowerPos n) (i : Fin e.col.val) :
    cornerPivotCol e i.castSucc < e.col := i.isLt

/-- The square whose last elimination pivot is indexed by a lower target entry. -/
def cornerPivotSquare (g : Matrix (Fin n) (Fin n) K) (e : LowerPos n) :
    Matrix (Fin (e.col.val + 1)) (Fin (e.col.val + 1)) K :=
  g.submatrix (cornerPivotRow e) (cornerPivotCol e)

/-- The leading square obtained by removing the final row and final column. -/
def cornerPivotPrefix (g : Matrix (Fin n) (Fin n) K) (e : LowerPos n) :
    Matrix (Fin e.col.val) (Fin e.col.val) K :=
  (cornerPivotSquare g e).submatrix Fin.castSucc Fin.castSucc

/-- The pivot of the advancing row is the consecutive corner determinant ratio. -/
noncomputable def cornerPivot (g : Matrix (Fin n) (Fin n) K) (e : LowerPos n) : K :=
  (cornerPivotSquare g e).det / (cornerPivotPrefix g e).det

/-- Strict Monge gives nonzero corner pivots with exactly the original target values. -/
theorem cornerPivot_value (ν : AddValuation K (WithTop Γ))
    {g : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget ν g) (e : LowerPos n) :
    cornerPivot g e ≠ 0 ∧ (cornerPivotPrefix g e).det ≠ 0 ∧
      ν (cornerPivot g e) = ν (g e.row e.col) := by
  have hS := isUniqueLeast_square_diagonal ν hT (cornerPivotRow_strictMono e)
    (cornerPivotCol_strictMono e) (cornerPivotCol_le_row e)
  have hP := isUniqueLeast_square_diagonal ν hT
    ((cornerPivotRow_strictMono e).comp Fin.strictMono_castSucc)
    ((cornerPivotCol_strictMono e).comp Fin.strictMono_castSucc)
    (fun i => cornerPivotCol_le_row e i.castSucc)
  have hnS : (cornerPivotSquare g e).det ≠ 0 := det_ne_zero_of_unique hS
  have hnP : (cornerPivotPrefix g e).det ≠ 0 := det_ne_zero_of_unique hP
  refine ⟨div_ne_zero hnS hnP, hnP, ?_⟩
  have hSval : ν (cornerPivotSquare g e).det =
      ∑ i, ν (g (cornerPivotRow e i) (cornerPivotCol e i)) := (val_det_sub_lt hS).2
  have hPval : ν (cornerPivotPrefix g e).det =
      ∑ i : Fin e.col.val, ν (g (cornerPivotRow e i.castSucc) (cornerPivotCol e i.castSucc)) :=
    (val_det_sub_lt hP).2
  have hSum : ν (cornerPivotSquare g e).det =
      ν (g e.row e.col) + ν (cornerPivotPrefix g e).det := by
    rw [hSval, hPval, Fin.sum_univ_castSucc, cornerPivotRow_last, cornerPivotCol_last, add_comm]
  change ν.toValuation ((cornerPivotSquare g e).det / (cornerPivotPrefix g e).det) =
    ν.toValuation (g e.row e.col)
  rw [Valuation.map_div]
  exact (div_eq_iff (ν.toValuation.ne_zero_iff.mpr hnP)).mpr hSum

end Counting
