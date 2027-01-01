module

public import SchubertCounting.Paper.CountingLetterRankTwoOrder
public import SchubertCounting.Paper.CountingDetOrderBlocks
public import SchubertCounting.Paper.CountingFixedJoinScalarExactProfile

/-!
# Deleting one block row and one block column

Let `A` be an invertible matrix of `(t + 1) × (t + 1)` blocks over `k((π))` and let `f` be the
`(r, c)` block of `A⁻¹`. Deleting block row `c` and block column `r` of `A` gives `Â`. Moving
this row and column to the last positions, `f` is the last diagonal block of the inverse, and
`A (Id, *; 0, f) = (Â, 0; *, Id)`. Taking determinants, `det Â = det A · det f` up to the
permutation, so `ord_π det Â = ord_π det A + ord_π det f`.
If the initial matrix of `f` at its minimum entry order `d` is invertible, the coefficient of
`π^{nd}` in `det f` is the determinant of the initial matrix, so `ord_π det f = n d`.

* `ordL_mul_field`: the order is additive on products over a field.
* `detOrder_submatrix_equivs`: reordering rows and columns separately keeps the determinant order.
* `detOrder_deleteBlock`: `ord_π det Â = ord_π det A + ord_π det f`.
* `detOrder_of_exactProfile`: a block with invertible initial matrix at order `d` has
  determinant order `n d`.
-/

@[expose] public section

namespace Counting.OrderMin

open Matrix SkewFields FixedJoin

noncomputable section

section Field

variable {k : Type*} [Field k]

/-- The `1 × 1` matrix with entry `x`. -/
private def single (x : Laur k) : Matrix (Fin 1) (Fin 1) (Laur k) := Matrix.of fun _ _ => x

private theorem detL_single (x : Laur k) : detL (single x) = x := by
  let _ : CommRing (Laur k) := laurCommRing k
  unfold detL single
  exact Matrix.det_unique _

/-- **The order is additive on products** over a field: `ord_π(xy) = ord_π x + ord_π y`. -/
theorem ordL_mul_field (x y : Laur k) : ordL (x * y) = ordL x + ordL y := by
  by_cases hx : x = 0
  · simp [hx, ordL]
  by_cases hy : y = 0
  · simp [hy, ordL]
  have hux : IsUnit (single x) := isUnit_of_detL_ne (by rw [detL_single]; exact hx)
  have huy : IsUnit (single y) := isUnit_of_detL_ne (by rw [detL_single]; exact hy)
  have hm : single x * single y = single (x * y) := by
    ext i j
    simp [single, Matrix.mul_apply]
  have h := detOrder_mul hux huy
  rw [hm, detOrder_eq_ordL_detL, detOrder_eq_ordL_detL, detOrder_eq_ordL_detL, detL_single,
    detL_single, detL_single] at h
  exact h

end Field

section Reorder

variable {D : Type*} [DivisionRing D] {m n : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

private theorem isIntUnit_perm (e₁ e₂ : m ≃ n) :
    IsIntUnit ((1 : Matrix n n (Laur D)).submatrix e₁ e₂) := by
  have hint (e e' : m ≃ n) : IsIntMat ((1 : Matrix n n (Laur D)).submatrix e e') := by
    intro i j
    by_cases h : e i = e' j
    · simp only [Matrix.submatrix_apply]
      rw [h, Matrix.one_apply_eq]
      exact isIntL_one (D := D)
    · simp only [Matrix.submatrix_apply, Matrix.one_apply_ne h]
      exact isIntL_zero (D := D)
  refine ⟨hint e₁ e₂, (1 : Matrix n n (Laur D)).submatrix e₂ e₁, hint e₂ e₁, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]

omit [DecidableEq m] in
private theorem submatrix_equivs_eq (A : Matrix n n (Laur D)) (e₁ e₂ : m ≃ n) :
    A.submatrix e₁ e₂ = A.submatrix e₁ e₁ * (1 : Matrix n n (Laur D)).submatrix e₁ e₂ := by
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]

private theorem isUnit_submatrix_equivs {A : Matrix n n (Laur D)} (hA : IsUnit A)
    (e₁ e₂ : m ≃ n) : IsUnit (A.submatrix e₁ e₂) := by
  rw [submatrix_equivs_eq]
  refine IsUnit.mul ?_ (isIntUnit_perm e₁ e₂).isUnit
  exact (MulEquiv.isUnit_map (Matrix.reindexRingEquiv (Laur D) e₁.symm)).mpr hA

/-- **Reordering rows and columns separately keeps the determinant order**: for bijections
`e₁`, `e₂`, `ord det A(e₁, e₂) = ord det A`. -/
theorem detOrder_submatrix_equivs (A : Matrix n n (Laur D)) (e₁ e₂ : m ≃ n) :
    detOrder (A.submatrix e₁ e₂) = detOrder A := by
  by_cases hA : IsUnit A
  · have h1 : IsUnit (A.submatrix e₁ e₁) :=
      (MulEquiv.isUnit_map (Matrix.reindexRingEquiv (Laur D) e₁.symm)).mpr hA
    rw [submatrix_equivs_eq, detOrder_mul h1 (isIntUnit_perm e₁ e₂).isUnit,
      detOrder_eq_zero_of_intUnit (isIntUnit_perm e₁ e₂), add_zero, detOrder_submatrix_equiv]
  · have hB : ¬ IsUnit (A.submatrix e₁ e₂) := fun hB => hA (by
      simpa using isUnit_submatrix_equivs hB e₁.symm e₂.symm)
    rw [detOrder_eq_top_iff.mpr hA, detOrder_eq_top_iff.mpr hB]

end Reorder

section Delete

variable {k : Type*} [Field k] {β : Type*} {t : ℕ}

/-- Block indices with the block `c` moved to the last position. -/
def lastBlockEquiv (c : Fin (t + 1)) : Fin (t + 1) × β ≃ (Fin t × β) ⊕ β :=
  ((finSuccEquiv' c).prodCongr (Equiv.refl β)).trans
    (((Equiv.optionEquivSumPUnit (Fin t) : Option (Fin t) ≃ Fin t ⊕ Unit).prodCongr
        (Equiv.refl β)).trans
      ((Equiv.sumProdDistrib (Fin t) Unit β).trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd β : Unit × β ≃ β))))

/-- The inverse of `lastBlockEquiv c` on a block index other than `c`. -/
@[simp] theorem lastBlockEquiv_symm_inl (c : Fin (t + 1)) (p : Fin t × β) :
    (lastBlockEquiv (β := β) c).symm (Sum.inl p) = (c.succAbove p.1, p.2) := by
  rcases p with ⟨i, x⟩
  simp [lastBlockEquiv, Equiv.sumProdDistrib, Equiv.optionEquivSumPUnit, finSuccEquiv'_symm_some]

/-- The inverse of `lastBlockEquiv c` on the block index `c`. -/
@[simp] theorem lastBlockEquiv_symm_inr (c : Fin (t + 1)) (x : β) :
    (lastBlockEquiv (β := β) c).symm (Sum.inr x) = (c, x) := by
  simp [lastBlockEquiv, Equiv.sumProdDistrib, Equiv.optionEquivSumPUnit, finSuccEquiv'_symm_none]

/-- The matrix with block row `c` and block column `r` deleted. -/
def deleteBlock (A : Matrix (Fin (t + 1) × β) (Fin (t + 1) × β) (Laur k)) (c r : Fin (t + 1)) :
    Matrix (Fin t × β) (Fin t × β) (Laur k) :=
  A.submatrix (fun p => (c.succAbove p.1, p.2)) (fun q => (r.succAbove q.1, q.2))

/-- The `(r, c)` block of a matrix of blocks. -/
def blockAt (P : Matrix (Fin (t + 1) × β) (Fin (t + 1) × β) (Laur k)) (r c : Fin (t + 1)) :
    Matrix β β (Laur k) :=
  fun x y => P (r, x) (c, y)

/-- **Deleting a block row and column**: for invertible `A`, with
`f` the `(r, c)` block of `A⁻¹` and `Â` the matrix without block row `c` and block column `r`,
`ord_π det Â = ord_π det A + ord_π det f`. -/
theorem detOrder_deleteBlock [Fintype β] [DecidableEq β]
    (A : Matrix (Fin (t + 1) × β) (Fin (t + 1) × β) (Laur k))
    (hA : IsUnit A) (r c : Fin (t + 1)) :
    detOrder (deleteBlock A c r) = detOrder A + detOrder (blockAt A⁻¹ r c) := by
  let _ : CommRing (Laur k) := laurCommRing k
  let eR := lastBlockEquiv (β := β) c
  let eC := lastBlockEquiv (β := β) r
  let A' := A.submatrix eR.symm eC.symm
  let B' := A⁻¹.submatrix eC.symm eR.symm
  have hAB : A' * B' = 1 := by
    change A.submatrix eR.symm eC.symm * A⁻¹.submatrix eC.symm eR.symm = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp
      hA), Matrix.submatrix_one_equiv]
  have h11 : A'.toBlocks₁₁ = deleteBlock A c r := by
    ext p q
    simp [A', Matrix.toBlocks₁₁, deleteBlock, eR, eC]
  have h22 : B'.toBlocks₂₂ = blockAt A⁻¹ r c := by
    ext x y
    simp [B', Matrix.toBlocks₂₂, blockAt, eR, eC]
  have hAB' := hAB
  rw [← Matrix.fromBlocks_toBlocks A', ← Matrix.fromBlocks_toBlocks B',
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hAB'
  obtain ⟨-, h12, -, h22'⟩ := Matrix.fromBlocks_inj.mp hAB'
  let M : Matrix ((Fin t × β) ⊕ β) ((Fin t × β) ⊕ β) (Laur k) :=
    Matrix.fromBlocks 1 B'.toBlocks₁₂ 0 B'.toBlocks₂₂
  have hprod : A' * M = Matrix.fromBlocks A'.toBlocks₁₁ 0 A'.toBlocks₂₁ 1 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A']
    simp only [M, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, h12, h22']
  have hdet : detL (deleteBlock A c r) = detL A' * detL (blockAt A⁻¹ r c) := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, Matrix.det_one, one_mul, mul_one, h11, h22] at h
    unfold detL
    exact h.symm
  rw [detOrder_eq_ordL_detL, hdet, ordL_mul_field, ← detOrder_eq_ordL_detL,
    ← detOrder_eq_ordL_detL]
  exact congrArg (· + detOrder (blockAt A⁻¹ r c)) (detOrder_submatrix_equivs A eR.symm eC.symm)

end Delete

section Exact

variable {D : Type} [DivisionRing D] {α : Type*} [Fintype α] [DecidableEq α]

/-- **A block with invertible initial matrix** at order `d` has determinant order `|α| d`: the
coefficient of `π^{|α| d}` in its determinant is the determinant of the initial matrix. -/
theorem detOrder_of_exactProfile {P : Matrix α α (Laur D)} {d : ℤ}
    (h : ExactScalarProfile P d) : detOrder P = ((Fintype.card α : ℤ) * d : ℤ) := by
  rcases h with ⟨hd, -⟩ | ⟨n, hn, hLead, hLower⟩
  · exact absurd hd WithTop.coe_ne_top
  have hnd : n = d := (WithTop.coe_injective hn).symm
  subst hnd
  let g := piScale (-n) P
  have hg : IsIntMat g := by
    intro i j e he
    change coeffL (piPow (-n) * P i j) e = 0
    rw [coeffL_piPow_mul]
    exact hLower i j _ (by omega)
  have hred : redMat g = laurCoeffMat P n := by
    ext i j
    change coeffL (piPow (-n) * P i j) 0 = coeffL (P i j) n
    rw [coeffL_piPow_mul, zero_sub, neg_neg]
  have hU : IsIntUnit g := isIntUnit_of_isUnit_redMat hg (hred ▸ hLead)
  have hP : P = 1 * diagonal (fun _ : α => (piPow n : Laur D)) * g := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.one_mul, Matrix.diagonal_mul, g, piScale, Matrix.of_apply]
    exact (piPow_mul_piPow_neg n (P i j)).symm
  refine detOrder_eq_finite ⟨1, g, fun _ => n, isIntUnit_one, hU, hP, ?_⟩
  simp [Finset.sum_const, Finset.card_univ]

end Exact

end

end Counting.OrderMin
