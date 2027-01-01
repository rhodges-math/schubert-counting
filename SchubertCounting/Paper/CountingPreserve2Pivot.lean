module

public import SchubertCounting.Paper.CountingPreserve2DetOrders

/-! # Pivots and the inverse corner ((7.50))

Tools for the proof of Proposition 7.48, for a pencil `A` of size `b + 1`.

* `exists_intUnit_row`, `exists_intUnit_col`: an integral row (column) with an entry of order
  zero is the last row (first column) of a unit over `𝒪`; these are the pivot operations of the
  proof;
* `cornerBlock M`: the bottom-left block `(M)_{b+1,1}` of a matrix of blocks of size `p`;
* (7.50) `output_inverse_corner`: `(η_r ⊗ Id) A(S)⁻¹ (η_c ⊗ Id) = π^{d_r+d_c} (N(S)⁻¹)_{b+1,1}`;
* `cornerBlock_isUnit`: the kernel argument: if `X` is invertible and so is the matrix obtained
  by deleting the first block row and the last block column, then `(X⁻¹)_{b+1,1}` is invertible.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields FixedJoin

noncomputable section

section Pivot

variable {S : Type*} [DivisionRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem redL_zero' : redL (0 : Laur S) = 0 := coeffL_zero 0

/-- An integral row `u` with an entry of order zero is the row `i₀` of a unit over `𝒪`. -/
theorem exists_intUnit_row (u : ι → Laur S) (hu : ∀ k, IsIntL (u k)) {k₀ : ι}
    (hk : redL (u k₀) ≠ 0) (i₀ : ι) :
    ∃ G : Matrix ι ι (Laur S), IsIntUnit G ∧ ∀ j, G i₀ j = u j := by
  let G : Matrix ι ι (Laur S) := Matrix.of fun i j =>
    if i = i₀ then u j else if Equiv.swap k₀ i₀ i = j then 1 else 0
  have hG : IsIntMat G := by
    intro i j
    simp only [G, Matrix.of_apply]
    split_ifs
    · exact hu j
    · exact isIntL_one
    · exact isIntL_zero
  refine ⟨G, isIntUnit_of_isUnit_redMat hG ?_, fun j => by simp [G]⟩
  have hrow : ∀ j, redMat G i₀ j = redL (u j) := fun j => by simp [G, redMat]
  have hoffr : ∀ i, i ≠ i₀ → ∀ j,
      redMat G i j = if Equiv.swap k₀ i₀ i = j then 1 else 0 := by
    intro i hi j
    by_cases h : Equiv.swap k₀ i₀ i = j
    · simp [G, redMat, hi, h, redL_one]
    · simp [G, redMat, hi, h, redL_zero']
  rw [isUnit_iff_mulVec_eq_zero]
  intro x hx
  have hoff : ∀ j, j ≠ k₀ → x j = 0 := by
    intro j hj
    have hne : Equiv.swap k₀ i₀ j ≠ i₀ := by
      intro h
      apply hj
      have h' := congrArg (Equiv.swap k₀ i₀) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h'
    have h := congrFun hx (Equiv.swap k₀ i₀ j)
    simp only [Matrix.mulVec, dotProduct, hoffr _ hne, Equiv.swap_apply_self, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply] at h
    exact h
  have h0 := congrFun hx i₀
  simp only [Matrix.mulVec, dotProduct, hrow, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single k₀ (fun l _ hl => by rw [hoff l hl, mul_zero]) (by simp)] at h0
  have hk0 : x k₀ = 0 := (mul_eq_zero.mp h0).resolve_left hk
  funext j
  by_cases hj : j = k₀
  · rw [hj, hk0]
    rfl
  · exact hoff j hj

/-- An integral column `v` with an entry of order zero is the column `j₀` of a unit over `𝒪`. -/
theorem exists_intUnit_col (v : ι → Laur S) (hv : ∀ k, IsIntL (v k)) {k₀ : ι}
    (hk : redL (v k₀) ≠ 0) (j₀ : ι) :
    ∃ G : Matrix ι ι (Laur S), IsIntUnit G ∧ ∀ i, G i j₀ = v i := by
  let G : Matrix ι ι (Laur S) := Matrix.of fun i j =>
    if j = j₀ then v i else if i = Equiv.swap k₀ j₀ j then 1 else 0
  have hG : IsIntMat G := by
    intro i j
    simp only [G, Matrix.of_apply]
    split_ifs
    · exact hv i
    · exact isIntL_one
    · exact isIntL_zero
  refine ⟨G, isIntUnit_of_isUnit_redMat hG ?_, fun i => by simp [G]⟩
  have hcol : ∀ i, redMat G i j₀ = redL (v i) := fun i => by simp [G, redMat]
  have hoffc : ∀ j, j ≠ j₀ → ∀ i,
      redMat G i j = if i = Equiv.swap k₀ j₀ j then 1 else 0 := by
    intro j hj i
    by_cases h : i = Equiv.swap k₀ j₀ j
    · simp [G, redMat, hj, h, redL_one]
    · simp [G, redMat, hj, h, redL_zero']
  rw [isUnit_iff_mulVec_eq_zero]
  intro x hx
  have hsplit : ∀ i, (redMat G *ᵥ x) i = redL (v i) * x j₀ +
      ∑ j, if j = j₀ then 0 else (if i = Equiv.swap k₀ j₀ j then 1 else 0) * x j := by
    intro i
    have hterm : ∀ j, redMat G i j * x j = (if j = j₀ then redL (v i) * x j₀ else 0) +
        (if j = j₀ then 0 else (if i = Equiv.swap k₀ j₀ j then 1 else 0) * x j) := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        rw [hcol]
        simp
      · rw [hoffc j hj]
        simp [hj]
    simp only [Matrix.mulVec, dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hj0 : x j₀ = 0 := by
    have h := congrFun hx k₀
    rw [hsplit, Finset.sum_eq_zero, add_zero] at h
    · exact (mul_eq_zero.mp h).resolve_left hk
    · intro j _
      by_cases hj : j = j₀
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right, zero_mul]
        intro h'
        apply hj
        have h'' := congrArg (Equiv.swap k₀ j₀) h'
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left, eq_comm] at h''
  funext j₁
  by_cases hj1 : j₁ = j₀
  · rw [hj1, hj0]
    rfl
  · have h := congrFun hx (Equiv.swap k₀ j₀ j₁)
    rw [hsplit, hj0, mul_zero, zero_add, Finset.sum_eq_single j₁] at h
    · rw [ite_eq_right hj1, ite_eq_left rfl, one_mul] at h
      exact h
    · intro j _ hj
      by_cases hjj : j = j₀
      · rw [ite_eq_left hjj]
      · rw [ite_eq_right hjj, ite_eq_right, zero_mul]
        intro h'
        exact hj ((Equiv.swap k₀ j₀).injective h').symm
    · simp

end Pivot

section Corner

variable {X : Type*} {b p : ℕ}

/-- The bottom-left block `(M)_{b+1,1}` of a square matrix of `(b + 1) × (b + 1)` blocks of
size `p`. -/
def cornerBlock (M : Matrix (Fin (b + 1) × Fin p) (Fin (b + 1) × Fin p) X) :
    Matrix (Fin p) (Fin p) X :=
  Matrix.of fun i j => M (Fin.last b, i) (0, j)

variable {E : Type*} [DivisionRing E]

/-- The output for the row `e_{b+1}^T` and the column `e_1` is the bottom-left block of the
inverse. -/
theorem outMat_single (M : Matrix (Fin (b + 1) × Fin p) (Fin (b + 1) × Fin p) (Laur E)) :
    outMat M (Pi.single (Fin.last b) 1) (Pi.single (0 : Fin (b + 1)) 1) =
      cornerBlock (Ring.inverse M) := by
  refine Matrix.ext fun i j => ?_
  simp only [outMat, cornerBlock, Matrix.of_apply, Matrix.mul_apply, repeatRow, repeatCol,
    Fintype.sum_prod_type, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero]
  simp

/-- **(7.50)** For basis changes with `η_r Q = π^{d_r} e_{b+1}^T` and `P η_c = π^{d_c} e_1`, the
output of an invertible evaluation `M` is `π^{d_r+d_c}` times the bottom-left block of
`((P ⊗ Id) M (Q ⊗ Id))⁻¹`. -/
theorem output_inverse_corner {M : Matrix (Fin (b + 1) × Fin p) (Fin (b + 1) × Fin p) (Laur E)}
    (hM : IsUnit M) {P Q : Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur E)} (hP : IsUnit P)
    (hQ : IsUnit Q) {ηr ηc : Fin (b + 1) → Laur E} {dr dc : ℤ}
    (hr : Matrix.vecMul ηr Q = Pi.single (Fin.last b) (piPow dr))
    (hc : P *ᵥ ηc = Pi.single (0 : Fin (b + 1)) (piPow dc)) :
    outMat M ηr ηc =
      (piPow (dr + dc) : Laur E) • cornerBlock (Ring.inverse (kronId P * M * kronId Q)) := by
  rw [← outMat_change hM hP hQ ηr ηc, hr, hc]
  have e : ∀ (k : Fin (b + 1)) (t : ℤ),
      (Pi.single k (piPow t) : Fin (b + 1) → Laur E) =
        fun l => piPow t * (Pi.single k (1 : Laur E) : Fin (b + 1) → Laur E) l := by
    intro k t
    funext l
    by_cases h : l = k
    · subst h
      simp
    · simp [h]
  rw [e, e, outMat_scale, outMat_single]

/-- **The kernel argument** of the proof of Proposition 7.48: if `X` is invertible and the matrix
obtained from `X` by deleting the first block row and the last block column is invertible, then
the bottom-left block of `X⁻¹` is invertible. -/
theorem cornerBlock_isUnit {M : Matrix (Fin (b + 1) × Fin p) (Fin (b + 1) × Fin p) E}
    (hM : IsUnit M)
    (hL : IsUnit (M.submatrix (Prod.map Fin.succ id) (Prod.map Fin.castSucc id))) :
    IsUnit (cornerBlock (Ring.inverse M)) := by
  rw [isUnit_iff_mulVec_eq_zero]
  intro y hy
  have hMMi : M * Ring.inverse M = 1 := Ring.mul_inverse_cancel M hM
  let v : Fin (b + 1) × Fin p → E := fun z => if z.1 = 0 then y z.2 else 0
  let x := Ring.inverse M *ᵥ v
  have hMx : M *ᵥ x = v := by
    simp only [x, Matrix.mulVec_mulVec, hMMi, Matrix.one_mulVec]
  have hlast : ∀ j, x (Fin.last b, j) = 0 := by
    intro j
    have h := congrFun hy j
    simp only [Matrix.mulVec, dotProduct, cornerBlock, Matrix.of_apply, Pi.zero_apply] at h
    simp only [x, v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fin.succ_ne_zero, ite_true, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
    exact h
  let x' : Fin b × Fin p → E := fun z => x (z.1.castSucc, z.2)
  have hx' : x' = 0 := by
    refine (isUnit_iff_mulVec_eq_zero _).mp hL x' ?_
    funext ⟨k, j⟩
    have h := congrFun hMx (k.succ, j)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
      hlast, mul_zero, Finset.sum_const_zero, add_zero, v, Fin.succ_ne_zero, ite_false] at h
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, x'] using h
  have hx : x = 0 := by
    funext ⟨z, j⟩
    induction z using Fin.lastCases with
    | last => exact hlast j
    | cast k => exact congrFun hx' (k, j)
  funext j
  have h := congrFun hMx (0, j)
  rw [hx, Matrix.mulVec_zero] at h
  simpa [v] using h.symm

end Corner

end

end Counting.Preserve
