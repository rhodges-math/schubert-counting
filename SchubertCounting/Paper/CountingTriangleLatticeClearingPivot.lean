module

public import SchubertCounting.Paper.CountingSpanRowPivots
public import SchubertCounting.Paper.CountingTriangleLatticeCovariance

/-! # Comparing intrinsic pivots with the bottom-up clearing pivots -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

private theorem rowBegins_vecMul_upper {B : Matrix (Fin n) (Fin n) K} (hB : InUpperBorel B)
    {u : Fin n → K} {t : Fin n} (hu : RowBegins u t) : RowBegins (u ᵥ* B) t := by
  have hp : (u ᵥ* B) t = u t * B t t := by
    rw [vecMul, dotProduct, Finset.sum_eq_single t]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hu.2 _ h, zero_mul]
      · rw [hB.1 _ _ h, mul_zero]
    · simp
  refine ⟨fun h => (mul_ne_zero hu.1 (hB.2 t).ne_zero) (hp.symm.trans h), fun j hj => ?_⟩
  rw [vecMul, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k t with hk | hk
  · rw [hu.2 _ hk, zero_mul]
  · rw [hB.1 _ _ (hj.trans_le hk), mul_zero]

private theorem span_upperRows_has_coeffs {B : Matrix (Fin n) (Fin n) K} {I : Set (Fin n)}
    {v : Fin n → K} (hv : v ∈ Submodule.span K (B.row '' I)) :
    ∃ u : Fin n → K, (∀ j, j ∉ I → u j = 0) ∧ u ᵥ* B = v := by
  classical
  let S : Submodule K (Fin n → K) :=
    { carrier := {u | ∀ j, j ∉ I → u j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro a b ha hb j hj
        change a j + b j = 0
        rw [ha j hj, hb j hj, add_zero]
      smul_mem' := by
        intro c a ha j hj
        change c * a j = 0
        rw [ha j hj, mul_zero] }
  have hS : Submodule.span K (B.row '' I) ≤ S.map B.vecMulLinear := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
    · have he : j ≠ i := fun he => hj (by simpa only [he] using hi)
      change (Pi.single i (1 : K) : Fin n → K) j = 0
      exact Pi.single_eq_of_ne (M := fun _ => K) he (1 : K)
    · change Pi.single i 1 ᵥ* B = B.row i
      rw [single_vecMul, one_smul]
  obtain ⟨u, hu, he⟩ := hS hv
  exact ⟨u, hu, he⟩

private theorem columnPivot_upperRows {B : Matrix (Fin n) (Fin n) K}
    (hB : InUpperBorel B) (I : Set (Fin n)) (j : Fin n) :
    ColumnPivot (Submodule.span K (B.row '' I)) j ↔ j ∈ I := by
  constructor
  · rintro ⟨x, hx, hlead⟩
    obtain ⟨u, hu, he⟩ := span_upperRows_has_coeffs hx
    have hu' : u ≠ 0 := fun h => hlead.ne_zero (by rw [← he, h, zero_vecMul])
    obtain ⟨i, hi⟩ := exists_rowBegins hu'
    have hib := rowBegins_vecMul_upper hB hi
    rw [he] at hib
    have hij := hlead.unique hib
    exact hij.symm ▸ (show i ∈ I from Classical.byContradiction fun hn => hi.1 (hu i hn))
  · intro hj
    exact ⟨B.row j, Submodule.subset_span ⟨j, hj, rfl⟩,
      ⟨(hB.2 j).ne_zero, fun k hk => hB.1 _ _ hk⟩⟩

private theorem rowPivotValue_upperRows (ν : AddValuation K (WithTop Γ))
    {B : Matrix (Fin n) (Fin n) K} (hB : InUpperBorel B) (I : Set (Fin n))
    {t : Fin n} (ht : t ∉ I) :
    rowPivotValue ν (Submodule.span K (B.row '' I)) (B.row t) = val0 ν (B t t) := by
  let W := Submodule.span K (B.row '' I)
  let x := B.row t
  let y := clearRow W x
  have hy : RowClearSpec W x y := clearRow_spec W x
  have hsmall (k : Fin n) (hk : k ≤ t) : (x - y) k = 0 := by
    by_contra hz
    have hne : x - y ≠ 0 := fun h => hz (by rw [h]; rfl)
    obtain ⟨j, hj⟩ := exists_rowBegins hne
    have hW : ColumnPivot W j := ⟨x - y, hy.1, hj⟩
    have hi := (columnPivot_upperRows hB I j).mp hW
    have hjk : j ≤ k := le_of_not_gt (fun h => hz (hj.2 k h))
    have hjt : j < t := lt_of_le_of_ne (hjk.trans hk) fun h => ht (h ▸ hi)
    exact hj.1 (by change B t j - y j = 0; rw [hB.1 _ _ hjt, hy.2 j hW, sub_zero])
  have he (k) (hk : k ≤ t) : y k = x k := (sub_eq_zero.mp (hsmall k hk)).symm
  have hlead : RowBegins y t :=
    ⟨by rw [he t le_rfl]; exact (hB.2 t).ne_zero,
      fun k hk => by rw [he k hk.le]; exact hB.1 _ _ hk⟩
  change leadingRowValue ν y = _
  rw [leadingRowValue_of_begins ν hlead, he t le_rfl]
  rfl

/-- In a permuted upper triangular matrix, bottom-up clearing reads the original upper
diagonal at the corresponding pivot column. -/
theorem bottomPivotValue_perm_upper (ν : AddValuation K (WithTop Γ))
    (ρ : Equiv.Perm (Fin n)) {B : Matrix (Fin n) (Fin n) K} (hB : InUpperBorel B) (i : Fin n) :
    bottomPivotValue ν (permBlock ρ * B) i = val0 ν (B (ρ.symm i) (ρ.symm i)) := by
  let I := {j : Fin n | i < ρ j}
  have hrow (j) : (permBlock ρ * B).row j = B.row (ρ.symm j) := funext fun _ =>
    permBlock_mul_apply _ _ _ _
  have hW : laterRowSpan (permBlock ρ * B) i = Submodule.span K (B.row '' I) := by
    unfold laterRowSpan
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨ρ.symm j, by simpa [I] using hj, (hrow j).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨ρ j, hj, by rw [hrow, Equiv.symm_apply_apply]⟩
  rw [bottomPivotValue, hW, hrow]
  apply rowPivotValue_upperRows ν hB I
  simp [I]

variable {m : ℕ} {K₀ V : Type*} [Field K₀] [AddCommGroup V]

/-- The identity-order pivot value equals the bottom-up clearing pivot of the reversed
matrix, read at the reversed row. -/
theorem matrixPivotValues_eq_bottomPivot (ν : AddValuation K₀ (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K₀)ˣ) (i : Fin (m + 1)) :
    matrixPivotValues ν ψ A i =
      ψ (bottomPivotValue ν (permBlock Fin.revPerm * A.val) i.rev) := by
  let F := Classical.choice (exists_lowerBruhatForm A)
  let P := permMatrixUnit K₀ (m + 1)
  let R := P Fin.revPerm
  let L := rowOrderFactor Fin.revPerm F.lower
  let C := P (Fin.revPerm * F.perm) * F.upper
  have hRR : R * R = 1 := Units.ext permBlock_rev_mul_self
  have hR : R⁻¹ = R := inv_eq_of_mul_eq_one_right hRR
  have hL : IsUpperUni L.val := rowOrderFactor_rev_upperUni F.lowerUni
  have hfac : R * A = L * C := by
    calc
      _ = R * (F.lower * P F.perm * F.upper) := congrArg (R * ·) F.factor_eq
      _ = _ := by
        change R * (F.lower * P F.perm * F.upper) =
          (R⁻¹ * F.lower * R) * (P (Fin.revPerm * F.perm) * F.upper)
        rw [map_mul]
        change R * (F.lower * P F.perm * F.upper) =
          (R⁻¹ * F.lower * R) * (R * P F.perm * F.upper)
        rw [hR]
        calc
          _ = R * F.lower * (R * R) * P F.perm * F.upper := by
            rw [hRR, mul_one]
            simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
  rw [matrixPivotValues_eq ν ψ F]
  change F.pivotValues ν ψ i = ψ (bottomPivotValue ν (R * A).val i.rev)
  rw [hfac, Units.val_mul, bottomPivotValue_mul_upper ν C.isUnit hL.inUpperBorel,
    hL.2, val0_one, add_zero]
  change F.pivotValues ν ψ i =
    ψ (bottomPivotValue ν (permBlock (Fin.revPerm * F.perm) * F.upper.val) i.rev)
  rw [bottomPivotValue_perm_upper ν _ F.upperBorel]
  change ψ (val0 ν (F.upper.val (F.perm.symm i) (F.perm.symm i))) =
    ψ (val0 ν (F.upper.val (F.perm.symm i.rev.rev) (F.perm.symm i.rev.rev)))
  rw [Fin.rev_rev]

end Counting
