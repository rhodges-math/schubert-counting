module

public import SchubertCounting.Paper.CountingBitStep3BoundDet

/-! # The Schur identity (8.7) and the order of the last inverse block

For a pencil `A` of size `b + 1` let `L = delLast A` be the pencil obtained by deleting the last
row and column of every coefficient. Grouping the block rows and columns of `A(T)` into the first
`b` and the last one (`lastSplit`), `L(T)` is the upper left block of `A(T)`, and the last diagonal
block of `A(T)⁻¹` is `A(T)⁻¹_{a,a}` (`lastBlock`), which is the product of Lemma 8.3 for
`η_r = e_a^T` and `η_c = e_a` (`outMat_last`).

* **(8.7)** `bit_complement`: replacing the last block column of the identity by the last block
  column of `A(T)⁻¹` and multiplying by `A(T)` gives the first block columns of `A(T)` followed by
  the last block column of the identity.
* `isOrdDet_complement`: hence (Lemma 7.25) `orddet L(T) = orddet A(T) + orddet A(T)⁻¹_{a,a}`,
  and `L(T)` is invertible.
* `isOrdDet_of_init`: a square matrix of size `h_*` with minimum entry order `δ` and invertible
  initial matrix has determinant order `h_* δ`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields CentralMultivar FixedJoin Preserve CostChange

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m b n : ℕ}

/-- The block indices `Fin (b + 1) × Fin n` grouped into the first `b` blocks and the last one. -/
def lastSplit (b n : ℕ) : (Fin b × Fin n) ⊕ Fin n ≃ Fin (b + 1) × Fin n where
  toFun := Sum.elim (fun x => (x.1.castSucc, x.2)) (fun p => (Fin.last b, p))
  invFun x := if h : x.1 = Fin.last b then Sum.inr x.2 else Sum.inl (x.1.castPred h, x.2)
  left_inv := by
    rintro (⟨k, p⟩ | p)
    · simp [Fin.castSucc_ne_last]
    · simp
  right_inv := by
    rintro ⟨i, p⟩
    by_cases h : i = Fin.last b
    · subst h
      simp
    · simp [h]

/-- The pencil `L`: delete the last row and column of every coefficient. -/
def delLast (A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur D)) :
    Option (Fin m) → Matrix (Fin b) (Fin b) (Laur D) :=
  fun i => (A i).submatrix Fin.castSucc Fin.castSucc

/-- The last diagonal block `M_{a,a}` of a matrix of `(b + 1) × (b + 1)` blocks of size `n`. -/
def lastBlock {R : Type*} (M : Matrix (Fin (b + 1) × Fin n) (Fin (b + 1) × Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  M.submatrix (fun p => (Fin.last b, p)) (fun q => (Fin.last b, q))

/-- Deleting the last row and column commutes with the bit change (8.4). -/
theorem delLast_bitPencil (ε : Option (Fin m) → Bool)
    (A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur D)) :
    delLast (bitPencil ε A) = bitPencil ε (delLast A) := rfl

/-- **(8.2)** For `η_r = e_a^T` and `η_c = e_a` the product of Lemma 8.3 is the block
`A(S)⁻¹_{a,a}`. -/
theorem outMat_last (M : Matrix (Fin (b + 1) × Fin n) (Fin (b + 1) × Fin n) (Laur D)) :
    outMat M (Pi.single (Fin.last b) 1) (Pi.single (Fin.last b) 1) =
      lastBlock (Ring.inverse M) := by
  refine Matrix.ext fun i j => ?_
  simp only [outMat, lastBlock, Matrix.submatrix_apply, Matrix.mul_apply, repeatRow, repeatCol,
    Matrix.of_apply, Fintype.sum_prod_type, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero]
  simp

/-- **(8.7)**, for a matrix `X` with right inverse `Y` in a two-block grouping:
`X (Id, Y₁₂; 0, Y₂₂) = (X₁₁, 0; X₂₁, Id)`. -/
theorem bit_complement {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Ring R] (X Y : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : X * Y = 1) :
    X * fromBlocks 1 Y.toBlocks₁₂ 0 Y.toBlocks₂₂ = fromBlocks X.toBlocks₁₁ 0 X.toBlocks₂₁ 1 := by
  have hb : fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ *
      fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ = 1 := by
    rw [fromBlocks_toBlocks, fromBlocks_toBlocks, h]
  rw [fromBlocks_multiply, ← fromBlocks_one] at hb
  obtain ⟨-, h12, -, h22⟩ := Matrix.fromBlocks_inj.1 hb
  conv_lhs => rw [← fromBlocks_toBlocks X]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, h12, h22]

/-- **(8.7) at `T`.** For a pencil `A` of size `b + 1` with `A(T)` invertible, in the grouping
`lastSplit`: `A(T) (Id, *; 0, A(T)⁻¹_{a,a}) = (L(T), 0; *, Id)`. -/
theorem bit_complement_at (A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (hA : IsUnit (tensMat A (optLetter T))) :
    (tensMat A (optLetter T)).submatrix (lastSplit b n) (lastSplit b n) *
        fromBlocks 1 ((Ring.inverse (tensMat A (optLetter T))).submatrix (lastSplit b n)
          (lastSplit b n)).toBlocks₁₂ 0 (lastBlock (Ring.inverse (tensMat A (optLetter T)))) =
      fromBlocks (tensMat (delLast A) (optLetter T)) 0
        ((tensMat A (optLetter T)).submatrix (lastSplit b n) (lastSplit b n)).toBlocks₂₁ 1 := by
  have h : (tensMat A (optLetter T)).submatrix (lastSplit b n) (lastSplit b n) *
      (Ring.inverse (tensMat A (optLetter T))).submatrix (lastSplit b n) (lastSplit b n) = 1 := by
    rw [submatrix_mul_equiv, Ring.mul_inverse_cancel _ hA, submatrix_one_equiv]
  exact bit_complement _ _ h

private theorem detOrder_fromBlocks_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (W : Matrix ι ι (Laur D)) :
    detOrder (fromBlocks W 0 0 (1 : Matrix κ κ (Laur D))) = detOrder W := by
  have h := detOrder_submatrix_equiv (fromBlocks W 0 0 (1 : Matrix κ κ (Laur D)))
    (Equiv.sumComm κ ι)
  change detOrder ((fromBlocks W 0 0 1).submatrix Sum.swap Sum.swap) = _ at h
  rw [fromBlocks_submatrix_sum_swap_sum_swap, detOrder_blockDiag_zero isIntUnit_one.isOrdDet] at h
  exact h.symm

/-- **The order formula from (8.7)** (Lemma 7.25): if `X Y = 1`, `orddet X = d` and the block
`Y₂₂` has determinant order `e`, then `X₁₁` is invertible with determinant order `d + e`. -/
theorem isOrdDet_complement {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X Y : Matrix (ι ⊕ κ) (ι ⊕ κ) (Laur D)} (h : X * Y = 1) {d e : ℤ} (hX : IsOrdDet X d)
    (hY : IsOrdDet Y.toBlocks₂₂ e) : IsOrdDet X.toBlocks₁₁ (d + e) := by
  have hZ : IsOrdDet (fromBlocks 1 Y.toBlocks₁₂ 0 Y.toBlocks₂₂) e := by
    have hfac : fromBlocks 1 Y.toBlocks₁₂ 0 Y.toBlocks₂₂ =
        fromBlocks (1 : Matrix ι ι (Laur D)) 0 0 Y.toBlocks₂₂ *
          fromBlocks (1 : Matrix ι ι (Laur D)) Y.toBlocks₁₂ 0 1 := by
      rw [fromBlocks_multiply]
      simp
    rw [hfac]
    have h1 := (IsOrdDet.fromBlocks_diag isIntUnit_one.isOrdDet hY).mul
      (isOrdDet_upper Y.toBlocks₁₂)
    simpa using h1
  have hW : detOrder (fromBlocks X.toBlocks₁₁ 0 X.toBlocks₂₁ 1) = ((d + e : ℤ) : WithTop ℤ) := by
    rw [← bit_complement X Y h, detOrder_eq_finite (hX.mul hZ)]
  have hfac : fromBlocks X.toBlocks₁₁ 0 X.toBlocks₂₁ (1 : Matrix κ κ (Laur D)) =
      fromBlocks X.toBlocks₁₁ 0 0 1 * fromBlocks 1 0 X.toBlocks₂₁ 1 := by
    rw [fromBlocks_multiply]
    simp
  rw [hfac, detOrder_mul_right_zero (isOrdDet_lower _), detOrder_fromBlocks_one] at hW
  have hu : IsUnit X.toBlocks₁₁ := by
    by_contra hn
    rw [detOrder_eq_top_iff.mpr hn] at hW
    exact WithTop.top_ne_coe hW
  obtain ⟨f, hf⟩ := exists_isOrdDet hu
  rw [detOrder_eq_finite hf, WithTop.coe_inj] at hW
  rwa [← hW]

/-- A square matrix with minimum entry order `δ` and invertible initial matrix has determinant
order `δ` times its size. -/
theorem isOrdDet_of_init {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Laur D)}
    {δ : ℤ} (hδ : minOrd M = δ) (hI : IsUnit (initMat M)) :
    IsOrdDet M (Fintype.card ι * δ) := by
  obtain ⟨hInt, -⟩ := scaled_of_minOrd hδ
  have h0 : IsOrdDet ((piPow (-δ) : Laur D) • M) 0 :=
    isOrdDet_zero_of_red hInt (initMat_eq hδ ▸ hI)
  have hM : M = diagonal (fun _ => (piPow δ : Laur D)) * ((piPow (-δ) : Laur D) • M) := by
    refine Matrix.ext fun x y => ?_
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, piPow_mul, add_neg_cancel,
      piPow_zero, one_mul]
  rw [hM]
  simpa using h0.scale δ

/-- **The order formula of the proof of Lemma 8.3.** For a pencil `A` of size `b + 1` with
`orddet A(T) = d`, if `A(T)⁻¹_{a,a}` has minimum entry order `δ` and invertible initial matrix,
then `L(T)` is invertible and `orddet L(T) = orddet A(T) + h_* δ`. -/
theorem complement_order (A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) {d δ : ℤ} (hd : IsOrdDet (tensMat A (optLetter T)) d)
    (hδ : minOrd (lastBlock (Ring.inverse (tensMat A (optLetter T)))) = δ)
    (hI : IsUnit (initMat (lastBlock (Ring.inverse (tensMat A (optLetter T)))))) :
    IsOrdDet (tensMat (delLast A) (optLetter T)) (d + n * δ) := by
  have h : (tensMat A (optLetter T)).submatrix (lastSplit b n) (lastSplit b n) *
      (Ring.inverse (tensMat A (optLetter T))).submatrix (lastSplit b n) (lastSplit b n) = 1 := by
    rw [submatrix_mul_equiv, Ring.mul_inverse_cancel _ hd.isUnit, submatrix_one_equiv]
  have hY := isOrdDet_of_init hδ hI
  rw [Fintype.card_fin] at hY
  exact isOrdDet_complement h (hd.submatrix (lastSplit b n)) hY

end

end Counting.BitStep
