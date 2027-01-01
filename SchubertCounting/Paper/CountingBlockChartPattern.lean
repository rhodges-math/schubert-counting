module

public import SchubertCounting.Paper.CountingBlockPerm
public import SchubertCounting.Paper.CountingFormulaSpace

/-! # The allowed entries for an opposite block sum -/

@[expose] public section

namespace Counting

open Matrix

/-- The first input block becomes the final block of value indices in the opposite. -/
@[simp] theorem opposite_blockSum_left {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (i : Fin m) :
    ((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm u U) (Fin.castAdd n i) =
      Fin.addNat (((Fin.revPerm : Equiv.Perm (Fin m)) * u) i) n := by
  apply Fin.ext
  have h := (u i).isLt
  simp only [Equiv.Perm.mul_apply, blockSumPerm_left, Fin.revPerm_apply, Fin.val_rev,
    Fin.val_castAdd, Fin.val_addNat]
  omega

/-- The second input block becomes the initial block of value indices in the opposite. -/
@[simp] theorem opposite_blockSum_right {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm u U) (Fin.natAdd m i) =
      Fin.castLE (Nat.le_add_left n m) (((Fin.revPerm : Equiv.Perm (Fin n)) * U) i) := by
  apply Fin.ext
  have h := (U i).isLt
  simp only [Equiv.Perm.mul_apply, blockSumPerm_right, Fin.revPerm_apply, Fin.val_rev,
    Fin.val_natAdd, Fin.val_castLE]
  omega

variable {K : Type*} [Field K]

/-- For a lower triangular matrix, the opposite block-sum condition on allowed
entries restricts only the two diagonal blocks. The lower rectangle is free. -/
theorem opposite_blockSum_upper_iff {m n : ℕ}
    (w : Equiv.Perm (Fin m)) (W : Equiv.Perm (Fin n))
    (T : Matrix (Fin (m + n)) (Fin (m + n)) K) (hT : ∀ i j, i < j → T i j = 0) :
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    let T₁ := T.submatrix (fun i : Fin m => Fin.addNat i n) (fun j : Fin m => Fin.addNat j n)
    let T₂ := T.submatrix (Fin.castLE (Nat.le_add_left n m)) (Fin.castLE (Nat.le_add_left n m))
    (∀ i j, j < i → T (z i) (z j) = 0) ↔
      (∀ i j : Fin m, j < i → T₁ (((Fin.revPerm : Equiv.Perm (Fin m)) * w) i)
        (((Fin.revPerm : Equiv.Perm (Fin m)) * w) j) = 0) ∧
      (∀ i j : Fin n, j < i → T₂ (((Fin.revPerm : Equiv.Perm (Fin n)) * W) i)
        (((Fin.revPerm : Equiv.Perm (Fin n)) * W) j) = 0) := by
  intro z T₁ T₂
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa only [z, T₁, submatrix_apply, opposite_blockSum_left] using
        h (Fin.castAdd n i) (Fin.castAdd n j) hij
    · intro i j hij
      have hj : Fin.natAdd m j < Fin.natAdd m i := Nat.add_lt_add_left hij m
      simpa only [z, T₂, submatrix_apply, opposite_blockSum_right] using
        h (Fin.natAdd m i) (Fin.natAdd m j) hj
  · rintro ⟨h₁, h₂⟩ i j hij
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i
    · obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
      · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left] at hij ⊢
        simpa only [z, T₁, submatrix_apply, opposite_blockSum_left] using
          h₁ a b (show b < a from hij)
      · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hij
        change m + b.val < a.val at hij
        have h := a.isLt
        omega
    · obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
      · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        change T (((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm w W) (Fin.natAdd m a))
          (((Fin.revPerm : Equiv.Perm (Fin (m + n))) * blockSumPerm w W) (Fin.castAdd n b)) = 0
        rw [opposite_blockSum_left, opposite_blockSum_right]
        apply hT
        have h := (((Fin.revPerm : Equiv.Perm (Fin n)) * W) a).isLt
        change (((Fin.revPerm : Equiv.Perm (Fin n)) * W) a).val <
          (((Fin.revPerm : Equiv.Perm (Fin m)) * w) b).val + n
        omega
      · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right] at hij ⊢
        have hj : b.val < a.val := Nat.lt_of_add_lt_add_left (show m + b.val < m + a.val from hij)
        simpa only [z, T₂, submatrix_apply, opposite_blockSum_right] using h₂ a b hj

end Counting
