module

public import SchubertCounting.Paper.CountingBlockChartProduct

/-! # Moving the component chart matrices into their value blocks -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

/-- On the inserted high prefix the shuffle adds the low-block size, and on the
low panel it removes the high prefix. All unused high positions are fixed. -/
theorem highBlockShuffle_apply_val (m n r : ℕ) (hr : r ≤ m) (i : Fin (m + n)) :
    (highBlockShuffle m n r hr i).val =
      if i.val < r then i.val + n else if i.val < r + n then i.val - r else i.val := by
  induction r generalizing i with
  | zero => simp [highBlockShuffle]
  | succ r ih =>
    let j : Fin m := ⟨r, hr⟩
    change (highBlockShuffle m n r (Nat.le_of_succ_le hr)
      (wordPerm (descBlock (j.addNat n) n (Nat.le_add_left n j.val)) i)).val = _
    rw [ih (Nat.le_of_succ_le hr), descBlock_prod_apply]
    simp only [j, Fin.val_addNat, Nat.add_sub_cancel]
    split_ifs <;> omega

/-- The full shuffle sends the initial interval to the high values. -/
@[simp] theorem highBlockShuffle_left {m n : ℕ} (i : Fin m) :
    highBlockShuffle m n m le_rfl (Fin.castAdd n i) = Fin.addNat i n := by
  apply Fin.ext
  simp [highBlockShuffle_apply_val, i.isLt]

/-- The full shuffle sends the final interval to the low values. -/
@[simp] theorem highBlockShuffle_right {m n : ℕ} (i : Fin n) :
    highBlockShuffle m n m le_rfl (Fin.natAdd m i) = Fin.castLE (Nat.le_add_left n m) i := by
  apply Fin.ext
  have hm : ¬ m + i.val < m := by omega
  have hn : m + i.val < m + n := Nat.add_lt_add_left i.isLt m
  simp only [highBlockShuffle_apply_val, Fin.val_natAdd, hm, hn, ↓reduceIte,
    Nat.add_sub_cancel_left, Fin.val_castLE]

/-- The indices of a block-diagonal matrix ordered by low values followed by high values. -/
def lowHighBlockEquiv (m n : ℕ) : Fin n ⊕ Fin m ≃ Fin (m + n) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm n m))

/-- The low indices come first. -/
@[simp] theorem lowHighBlockEquiv_low {m n : ℕ} (i : Fin n) :
    lowHighBlockEquiv m n (Sum.inl i) = Fin.castLE (Nat.le_add_left n m) i := rfl

/-- The high indices follow the `n` low indices. -/
@[simp] theorem lowHighBlockEquiv_high {m n : ℕ} (i : Fin m) :
    lowHighBlockEquiv m n (Sum.inr i) = Fin.addNat i n := Fin.ext (Nat.add_comm n i.val)

variable {Q : Type*} [Ring Q]

/-- A diagonal low block and high block in the row order of the opposite. -/
def lowHighBlockMatrix {m n : ℕ} (A : Matrix (Fin n) (Fin n) Q) (B : Matrix (Fin m) (Fin m) Q) :
    Matrix (Fin (m + n)) (Fin (m + n)) Q :=
  (fromBlocks A 0 0 B).submatrix (lowHighBlockEquiv m n).symm (lowHighBlockEquiv m n).symm

/-- The low diagonal block of `lowHighBlockMatrix A B` is `A`. -/
@[simp] theorem lowHighBlockMatrix_low {m n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (B : Matrix (Fin m) (Fin m) Q) (i j : Fin n) :
    lowHighBlockMatrix A B (Fin.castLE (Nat.le_add_left n m) i)
      (Fin.castLE (Nat.le_add_left n m) j) = A i j := by
  rw [← lowHighBlockEquiv_low, ← lowHighBlockEquiv_low]
  simp only [lowHighBlockMatrix, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁]

/-- The high diagonal block of `lowHighBlockMatrix A B` is `B`. -/
@[simp] theorem lowHighBlockMatrix_high {m n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (B : Matrix (Fin m) (Fin m) Q) (i j : Fin m) :
    lowHighBlockMatrix A B (Fin.addNat i n) (Fin.addNat j n) = B i j := by
  rw [← lowHighBlockEquiv_high, ← lowHighBlockEquiv_high]
  simp only [lowHighBlockMatrix, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₂]

/-- The block of `lowHighBlockMatrix A B` in low rows and high columns vanishes. -/
@[simp] theorem lowHighBlockMatrix_low_high {m n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (B : Matrix (Fin m) (Fin m) Q) (i : Fin n) (j : Fin m) :
    lowHighBlockMatrix A B (Fin.castLE (Nat.le_add_left n m) i) (Fin.addNat j n) = 0 := by
  rw [← lowHighBlockEquiv_low, ← lowHighBlockEquiv_high]
  simp only [lowHighBlockMatrix, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₂,
    Matrix.zero_apply]

/-- The block of `lowHighBlockMatrix A B` in high rows and low columns vanishes. -/
@[simp] theorem lowHighBlockMatrix_high_low {m n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (B : Matrix (Fin m) (Fin m) Q) (i : Fin m) (j : Fin n) :
    lowHighBlockMatrix A B (Fin.addNat i n) (Fin.castLE (Nat.le_add_left n m) j) = 0 := by
  rw [← lowHighBlockEquiv_high, ← lowHighBlockEquiv_low]
  simp only [lowHighBlockMatrix, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁,
    Matrix.zero_apply]

/-- The block-diagonal matrix of two identities is the identity. -/
@[simp] theorem lowHighBlockMatrix_one (m n : ℕ) :
    lowHighBlockMatrix (1 : Matrix (Fin n) (Fin n) Q) (1 : Matrix (Fin m) (Fin m) Q) = 1 := by
  rw [lowHighBlockMatrix, fromBlocks_one, submatrix_one_equiv]

/-- Block-diagonal matrices multiply blockwise. -/
theorem lowHighBlockMatrix_mul {m n : ℕ} (A C : Matrix (Fin n) (Fin n) Q)
    (B D : Matrix (Fin m) (Fin m) Q) :
    lowHighBlockMatrix (A * C) (B * D) = lowHighBlockMatrix A B * lowHighBlockMatrix C D := by
  simp [lowHighBlockMatrix, submatrix_mul_equiv, fromBlocks_multiply]

private theorem lowPrefixChartMatrix_eq {m n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    lowPrefixChartMatrix (m := m) A = lowHighBlockMatrix A (1 : Matrix (Fin m) (Fin m) Q) := by
  rfl

private theorem shuffle_mul_prefixChartMatrix {m n : ℕ} (B : Matrix (Fin m) (Fin m) Q) :
    permBlock (highBlockShuffle m n m le_rfl) * prefixChartMatrix n B =
      lowHighBlockMatrix (1 : Matrix (Fin n) (Fin n) Q) B *
        permBlock (highBlockShuffle m n m le_rfl) := by
  let P := highBlockShuffle m n m le_rfl
  ext i j
  obtain ⟨i, rfl⟩ := P.surjective i
  rw [permBlock_mul_apply, mul_permBlock_apply, Equiv.symm_apply_apply]
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [P, prefixChartMatrix]

private theorem lowHighBlockMatrix_permBlock_shuffle {m n : ℕ}
    (w : Equiv.Perm (Fin m)) (W : Equiv.Perm (Fin n)) :
    lowHighBlockMatrix (permBlock (Fin.revPerm * W)) (permBlock (Fin.revPerm * w)) *
        permBlock (highBlockShuffle m n m le_rfl) =
      (permBlock (Fin.revPerm * blockSumPerm w W) : Matrix (Fin (m + n)) (Fin (m + n)) Q) := by
  ext i j
  rw [mul_permBlock_apply, permBlock_apply]
  obtain ⟨i | i, rfl⟩ := (lowHighBlockEquiv m n).surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
  · have hn : Fin.castLE (Nat.le_add_left n m) i ≠
        Fin.addNat (Fin.rev (w j)) n := by
      intro h
      have h₀ := congrArg (fun t : Fin (m + n) => t.val) h
      change i.val = (Fin.rev (w j)).val + n at h₀
      have hi := i.isLt
      omega
    simp [hn]
  · simp [permBlock_apply, Fin.ext_iff]
  · simp [permBlock_apply, Fin.ext_iff]
  · have hn : Fin.addNat i n ≠
        Fin.castLE (Nat.le_add_left n m) (Fin.rev (W j)) := by
      intro h
      have h₀ := congrArg (fun t : Fin (m + n) => t.val) h
      change i.val + n = (Fin.rev (W j)).val at h₀
      have hj := (((Fin.revPerm : Equiv.Perm (Fin n)) * W) j).isLt
      omega
    simp [hn]

/-- The shear matrix of an opposite block sum is exactly the block diagonal of
the two component shear charts, with their respective parameter lists. -/
theorem shearX_opposite_blockSum_product {m n : ℕ}
    (u w : Equiv.Perm (Fin m)) (U W : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    let aL : Equiv.Perm (Fin n) := Fin.revPerm * U
    let zL : Equiv.Perm (Fin n) := Fin.revPerm * W
    let aH : Equiv.Perm (Fin m) := Fin.revPerm * u
    let zH : Equiv.Perm (Fin m) := Fin.revPerm * w
    (permutationCoxeterSystem (m + n)).BruhatLE z a →
    (permutationCoxeterSystem n).BruhatLE zL aL →
    (permutationCoxeterSystem m).BruhatLE zH aH →
    shearX a z q = lowHighBlockMatrix (shearX aL zL q)
      (shearX aH zH (fun j => q (j + paramCount aL zL))) := by
  intro a z aL zL aH zH hz hzL hzH
  let qH (i : ℕ) := q (i + paramCount aL zL)
  let P := highBlockShuffle m n m le_rfl
  have h : chartMatrix a z q = lowPrefixChartMatrix (chartMatrix aL zL q) *
      permBlock P * prefixChartMatrix n (chartMatrix aH zH qH) :=
    chartMatrix_opposite_blockSum_product u w U W q
  rw [lowPrefixChartMatrix_eq, mul_assoc, shuffle_mul_prefixChartMatrix, ← mul_assoc,
    ← lowHighBlockMatrix_mul, mul_one, one_mul, chartMatrix_eq hzL, chartMatrix_eq hzH,
    lowHighBlockMatrix_mul, mul_assoc, lowHighBlockMatrix_permBlock_shuffle w W,
    chartMatrix_eq hz] at h
  change shearX a z q * permBlock z =
      lowHighBlockMatrix (shearX aL zL q) (shearX aH zH qH) * permBlock z at h
  have hInv : permBlock z * (permBlock z.symm : Matrix (Fin (m + n)) (Fin (m + n)) Q) = 1 := by
    rw [permBlock_mul, show z * z.symm = 1 from mul_inv_cancel z, permBlock_one]
  have h' := congrArg (fun M : Matrix (Fin (m + n)) (Fin (m + n)) Q => M * permBlock z.symm) h
  simpa only [mul_assoc, hInv, mul_one] using h'

end Counting
