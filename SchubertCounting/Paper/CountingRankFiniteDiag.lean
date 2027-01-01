module

public import SchubertCounting.Paper.CountingRankFiniteElim

/-!
# Gaussian elimination inside a division subring, continued (for evaluation at generic matrices)

`Counting.exists_diag_mem`, `Counting.exists_orddet_mem`: for a division subring `S` of `D((π))`
containing `π`, every invertible square with entries in `S` is `P diag(π^{μ_i}) Q` with `P`, `Q`
units over `𝒪` whose entries and inverse entries lie in `S`. The steps are those of
`Counting.exists_diag_fin`: permutations, an elementary column and row operation with the pivot,
normalization of the pivot to a power of `π`, and induction on the Schur complement.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {S : Subfield (Laur D)}

/-- Column operations with entries in `S` are units over `𝒪` inside `S`. -/
theorem isIntUnitIn_one_add_colMat {n : ℕ} {v : Fin n → Laur D} (hv : ∀ i, IsIntL (v i))
    (hS : ∀ i, v i ∈ S) : IsIntUnitIn S (1 + colMat v) := by
  have hsq : colMat v * colMat v = 0 := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  have hneg : colMat (-v) = -colMat v := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
  obtain ⟨e1, e2⟩ := one_add_mul_one_add_neg hsq
  have hm : ∀ {w : Fin n → Laur D}, (∀ i, w i ∈ S) → ∀ i j, (1 + colMat w) i j ∈ S :=
    fun hw i j => by
      rw [Matrix.add_apply]
      refine S.add_mem ?_ ?_
      · rw [Matrix.one_apply]
        split_ifs
        exacts [S.one_mem, S.zero_mem]
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact S.zero_mem
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact hw i
          · exact S.zero_mem
  exact ⟨(isIntUnit_one_add_colMat hv).1, hm hS, 1 + colMat (-v),
    (isIntUnit_one_add_colMat fun i => isIntL_neg (hv i)).1, hm fun i => S.neg_mem (hS i),
    by rw [hneg]; exact e1, by rw [hneg]; exact e2⟩

/-- Row operations with entries in `S` are units over `𝒪` inside `S`. -/
theorem isIntUnitIn_one_add_rowMat {n : ℕ} {w : Fin n → Laur D} (hw : ∀ j, IsIntL (w j))
    (hS : ∀ j, w j ∈ S) : IsIntUnitIn S (1 + rowMat w) := by
  have hsq : rowMat w * rowMat w = 0 := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  have hneg : rowMat (-w) = -rowMat w := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
  obtain ⟨e1, e2⟩ := one_add_mul_one_add_neg hsq
  have hm : ∀ {w : Fin n → Laur D}, (∀ j, w j ∈ S) → ∀ i j, (1 + rowMat w) i j ∈ S :=
    fun hw i j => by
      rw [Matrix.add_apply]
      refine S.add_mem ?_ ?_
      · rw [Matrix.one_apply]
        split_ifs
        exacts [S.one_mem, S.zero_mem]
      · refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact S.zero_mem
          · exact hw j
        · exact S.zero_mem
  exact ⟨(isIntUnit_one_add_rowMat hw).1, hm hS, 1 + rowMat (-w),
    (isIntUnit_one_add_rowMat fun j => isIntL_neg (hw j)).1, hm fun j => S.neg_mem (hS j),
    by rw [hneg]; exact e1, by rw [hneg]; exact e2⟩

/-- Block-diagonal matrices with entries in `S`. -/
theorem blk_mem {n : ℕ} {a : Laur D} {B : Matrix (Fin n) (Fin n) (Laur D)} (ha : a ∈ S)
    (hB : ∀ i j, B i j ∈ S) (i j : Fin (n + 1)) : blk a B i j ∈ S := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact ha
  · exact S.zero_mem
  · exact S.zero_mem
  · exact hB i j

/-- Block-diagonal units over `𝒪` inside `S`. -/
theorem isIntUnitIn_blk {n : ℕ} {u u' : Laur D} (hu : IsIntL u) (hu' : IsIntL u')
    (h1 : u * u' = 1) (h2 : u' * u = 1) (huS : u ∈ S) (hu'S : u' ∈ S)
    {P : Matrix (Fin n) (Fin n) (Laur D)} (hP : IsIntUnitIn S P) : IsIntUnitIn S (blk u P) := by
  obtain ⟨hPi, hPS, P', hP'i, hP'S, e1, e2⟩ := hP
  obtain ⟨hb, -⟩ := isIntUnit_blk hu hu' h1 h2 ⟨hPi, P', hP'i, e1, e2⟩
  have hb' := (isIntUnit_blk hu' hu h2 h1 ⟨hP'i, P, hPi, e2, e1⟩).1
  exact ⟨hb, blk_mem huS hPS, blk u' P', hb', blk_mem hu'S hP'S,
    by rw [blk_mul, h1, e1, blk_one], by rw [blk_mul, h2, e2, blk_one]⟩

/-- Reindexing preserves units over `𝒪` inside `S`. -/
theorem IsIntUnitIn.submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {P : Matrix n n (Laur D)} (hP : IsIntUnitIn S P) (e : m ≃ n) :
    IsIntUnitIn S (P.submatrix e e) := by
  obtain ⟨hPi, hPS, P', hP'i, hP'S, h1, h2⟩ := hP
  refine ⟨fun i j => hPi _ _, fun i j => hPS _ _, P'.submatrix e e, fun i j => hP'i _ _,
    fun i j => hP'S _ _, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]

/-- **Gaussian elimination in `S`**: an invertible square of size `n` with entries in `S` is
`P diag(π^{μ_i}) Q` with `P`, `Q` units over `𝒪` with entries and inverse entries in `S`. -/
theorem exists_diag_mem (hπ : piPow 1 ∈ S) : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (Laur D)),
    IsUnit M → (∀ i j, M i j ∈ S) → ∃ (P Q : Matrix (Fin n) (Fin n) (Laur D)) (μ : Fin n → ℤ),
      IsIntUnitIn S P ∧ IsIntUnitIn S Q ∧ M = P * diagonal (fun i => piPow (μ i)) * Q
  | 0, M, _, _ => ⟨1, 1, fun _ => 0, isIntUnitIn_one, isIntUnitIn_one, Subsingleton.elim _ _⟩
  | n + 1, M, hM, hMS => by
    classical
    have hne :
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => M p.1 p.2 ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : M = 0 := Matrix.ext fun i j => not_not.mp (h (Finset.mem_univ (i, j)))
      rw [this] at hM
      exact not_isUnit_zero hM
    obtain ⟨⟨i0, j0⟩, h0, hmin⟩ := Finset.exists_min_image _ (fun p => ordZ (M p.1 p.2)) hne
    have h0' : M i0 j0 ≠ 0 := (Finset.mem_filter.mp h0).2
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j0
    let M1 := M.submatrix σ τ
    have hM1S : ∀ i j, M1 i j ∈ S := fun i j => hMS _ _
    have hM1 : M = permMat σ * M1 * permMat τ := by
      refine Matrix.ext fun i j => ?_
      rw [mul_permMat, permMat_mul]
      simp only [M1, Matrix.submatrix_apply, σ, τ, Equiv.swap_apply_self, Equiv.apply_symm_apply]
    have hc : M1 0 0 ≠ 0 := by
      simpa [M1, σ, τ, Equiv.swap_apply_left] using h0'
    have hmin1 : ∀ i j, M1 i j ≠ 0 → ordZ (M1 0 0) ≤ ordZ (M1 i j) := fun i j hij => by
      have := hmin (σ i, τ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      simpa [M1, σ, τ, Equiv.swap_apply_left] using this
    have hstep := elim_step M1 hc
    set c := M1 0 0 with hcdef
    have hcS : c ∈ S := hM1S 0 0
    have hciS : c⁻¹ ∈ S := S.inv_mem hcS
    set M'' : Matrix (Fin n) (Fin n) (Laur D) := fun i j =>
      M1 i.succ j.succ - M1 i.succ 0 * c⁻¹ * M1 0 j.succ with hM''def
    have hM''S : ∀ i j, M'' i j ∈ S := fun i j =>
      S.sub_mem (hM1S _ _) (S.mul_mem (S.mul_mem (hM1S _ _) hciS) (hM1S _ _))
    have hL : IsIntUnitIn S (1 + colMat fun i => M1 i.succ 0 * c⁻¹) :=
      isIntUnitIn_one_add_colMat (fun i => (isIntL_mul_inv_of_le hc (hmin1 _ _)).1)
        fun i => S.mul_mem (hM1S _ _) hciS
    have hR : IsIntUnitIn S (1 + rowMat fun j => c⁻¹ * M1 0 j.succ) :=
      isIntUnitIn_one_add_rowMat (fun j => (isIntL_mul_inv_of_le hc (hmin1 _ _)).2)
        fun j => S.mul_mem hciS (hM1S _ _)
    have hM1u : IsUnit M1 := isUnit_of_mul_mul (isIntUnit_permMat σ).isUnit
      (isIntUnit_permMat τ).isUnit (hM1 ▸ hM)
    have hB : IsUnit (blk c M'') :=
      isUnit_of_mul_mul hL.isIntUnit.isUnit hR.isIntUnit.isUnit (hstep ▸ hM1u)
    obtain ⟨P'', Q'', μ'', hP'', hQ'', hM''⟩ :=
      exists_diag_mem hπ n M'' (isUnit_of_blk hB) hM''S
    obtain ⟨u, hu, hru, hcu⟩ := eq_piPow_mul_unit hc
    obtain ⟨hu', -⟩ := isIntL_inv hu hru
    have hu0 : u ≠ 0 := fun h => hru (by rw [h]; rfl)
    have huS : u ∈ S := by
      have e : u = piPow (-ordZ c) * c :=
        calc u = piPow (-ordZ c) * (piPow (ordZ c) * u) := by
              rw [← mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, one_mul]
          _ = piPow (-ordZ c) * c := by rw [← hcu]
      rw [e]
      exact S.mul_mem (piPow_mem hπ _) hcS
    refine ⟨permMat σ * (1 + colMat fun i => M1 i.succ 0 * c⁻¹) * blk u P'',
      blk 1 Q'' * (1 + rowMat fun j => c⁻¹ * M1 0 j.succ) * permMat τ, Fin.cons (ordZ c) μ'',
      ((isIntUnitIn_permMat σ).mul hL).mul
        (isIntUnitIn_blk hu hu' (mul_inv_cancel₀ hu0) (inv_mul_cancel₀ hu0) huS (S.inv_mem huS)
          hP''),
      ((isIntUnitIn_blk isIntL_one isIntL_one (mul_one 1) (mul_one 1) S.one_mem S.one_mem
        hQ'').mul hR).mul (isIntUnitIn_permMat τ), ?_⟩
    have hblk : blk u P'' * blk (piPow (ordZ c)) (diagonal fun i => piPow (μ'' i)) * blk 1 Q'' =
        blk c M'' := by
      rw [blk_mul, blk_mul, mul_one, ← hM'', ← piPow_comm, ← hcu]
    have hblk' : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Laur D),
        blk u P'' * (blk (piPow (ordZ c)) (diagonal fun i => piPow (μ'' i)) * (blk 1 Q'' * X)) =
          blk c M'' * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hblk]
    rw [← blk_diag]
    conv_lhs => rw [hM1, hstep]
    simp only [Matrix.mul_assoc]
    rw [hblk']

/-- **Determinant orders inside `S`**: an invertible square with entries in `S` (indexed by any
finite type) is `P diag(π^{μ_i}) Q` with `P`, `Q` units over `𝒪` with entries and inverse entries
in `S`. -/
theorem exists_orddet_mem (hπ : piPow 1 ∈ S) {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (Laur D)} (hM : IsUnit M) (hMS : ∀ i j, M i j ∈ S) :
    ∃ (P Q : Matrix n n (Laur D)) (μ : n → ℤ), IsIntUnitIn S P ∧ IsIntUnitIn S Q ∧
      M = P * diagonal (fun i => piPow (μ i)) * Q := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  obtain ⟨P, Q, μ, hP, hQ, h⟩ := exists_diag_mem hπ _ (M.submatrix e e)
    (isUnit_submatrix hM e) fun i j => hMS _ _
  refine ⟨P.submatrix e.symm e.symm, Q.submatrix e.symm e.symm, μ ∘ e.symm, hP.submatrix _,
    hQ.submatrix _, ?_⟩
  have h1 : M = (M.submatrix e e).submatrix e.symm e.symm := by
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [h1, h, ← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm,
    Matrix.submatrix_diagonal_equiv]
  rfl

end Counting
