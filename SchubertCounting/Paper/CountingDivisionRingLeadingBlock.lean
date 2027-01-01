module

public import SchubertCounting.Paper.CountingDivisionRingPivotPrefix

/-! # Matrix blocks at the first coordinate -/

@[expose] public section

namespace Counting
namespace LeadingBlock

open Matrix

variable {R S : Type*} {n : ℕ}

/-- Split the first coordinate from the remaining coordinates in a square matrix. -/
def matrix (a : R) (b c : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => Fin.cases (Fin.cases a b j) (fun i => Fin.cases (c i) (A i) j) i

/-- The corner entry of the block matrix is `a`. -/
@[simp] theorem zero_zero (a : R) (b c : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    matrix a b c A 0 0 = a := rfl

/-- The first row of the block matrix, after the corner, is `b`. -/
@[simp] theorem zero_succ (a : R) (b c : Fin n → R) (A : Matrix (Fin n) (Fin n) R)
    (j : Fin n) : matrix a b c A 0 j.succ = b j := rfl

/-- The first column of the block matrix, below the corner, is `c`. -/
@[simp] theorem succ_zero (a : R) (b c : Fin n → R) (A : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : matrix a b c A i.succ 0 = c i := rfl

/-- The tail block of the block matrix is `A`. -/
@[simp] theorem succ_succ (a : R) (b c : Fin n → R) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : matrix a b c A i.succ j.succ = A i j := rfl

/-- A square matrix is the block matrix of its corner, first row, first column and tail. -/
theorem rebuild (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    matrix (A 0 0) (fun j => A 0 j.succ) (fun i => A i.succ 0)
        (A.submatrix Fin.succ Fin.succ) = A := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

variable [Ring R]

/-- Applying a ring homomorphism entrywise acts on each block. -/
theorem map [Ring S] (f : R →+* S) (a : R) (b c : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    (matrix a b c A).map f = matrix (f a) (f ∘ b) (f ∘ c) (A.map f) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

/-- The identity is the block matrix with corner `1`, zero borders and identity tail. -/
theorem one : matrix (n := n) (1 : R) 0 0 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm]

/-- The product of two block matrices, block by block. -/
theorem mul (a a' : R) (b b' c c' : Fin n → R) (A A' : Matrix (Fin n) (Fin n) R) :
    matrix a b c A * matrix a' b' c' A' =
      matrix (a * a' + ∑ k, b k * c' k)
        (fun j => a * b' j + ∑ k, b k * A' k j)
        (fun i => c i * a' + ∑ k, A i k * c' k)
        (fun i j => c i * b' j + (A * A') i j) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, zero_zero, zero_succ, succ_zero,
        succ_succ] <;> rfl

/-- Block diagonal matrices multiply blockwise. -/
theorem diagonal_mul (a a' : R) (A A' : Matrix (Fin n) (Fin n) R) :
    matrix a 0 0 A * matrix a' 0 0 A' = matrix (a * a') 0 0 (A * A') := by
  rw [mul]
  simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rfl

/-- A block diagonal matrix is a unit exactly when its corner and its tail are. -/
theorem isUnit_diagonal_iff (a : R) (A : Matrix (Fin n) (Fin n) R) :
    IsUnit (matrix a 0 0 A) ↔ IsUnit a ∧ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    let V := u.inv
    have hV : matrix a 0 0 A * V = 1 := hu ▸ u.val_inv
    have hV' : V * matrix a 0 0 A = 1 := hu ▸ u.inv_val
    let Z := V.submatrix Fin.succ Fin.succ
    have hr : V = matrix (V 0 0) (fun j => V 0 j.succ) (fun i => V i.succ 0) Z :=
      (rebuild V).symm
    rw [hr, mul, ← one] at hV hV'
    have ha : a * V 0 0 + ∑ k : Fin n, (0 : R) * V k.succ 0 = 1 :=
      congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) R => X 0 0) hV
    have ha' : V 0 0 * a + ∑ k : Fin n, V 0 k.succ * (0 : R) = 1 :=
      congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) R => X 0 0) hV'
    have hA (i j : Fin n) : 0 * V 0 j.succ + (A * Z) i j = (1 : Matrix _ _ R) i j :=
      congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) R => X i.succ j.succ) hV
    have hA' (i j : Fin n) : V i.succ 0 * 0 + (Z * A) i j = (1 : Matrix _ _ R) i j :=
      congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) R => X i.succ j.succ) hV'
    refine ⟨⟨⟨a, V 0 0, ?_, ?_⟩, rfl⟩, ⟨⟨A, Z, ?_, ?_⟩, rfl⟩⟩
    · simpa only [zero_mul, Finset.sum_const_zero, add_zero] using ha
    · simpa only [mul_zero, Finset.sum_const_zero, add_zero] using ha'
    · exact Matrix.ext fun i j => by simpa only [zero_mul, zero_add] using hA i j
    · exact Matrix.ext fun i j => by simpa only [mul_zero, zero_add] using hA' i j
  · rintro ⟨⟨u, rfl⟩, ⟨V, rfl⟩⟩
    refine ⟨⟨matrix u.val 0 0 V.val, matrix u.inv 0 0 V.inv, ?_, ?_⟩, rfl⟩
    · rw [diagonal_mul, u.val_inv, V.val_inv, one]
    · rw [diagonal_mul, u.inv_val, V.inv_val, one]

/-- A lower unitriangular tail with corner `1` and zero first row gives a lower unitriangular
matrix. -/
theorem lowerUni (c : Fin n → R) {A : Matrix (Fin n) (Fin n) R} (hA : IsLowerUni A) :
    IsLowerUni (matrix 1 0 c A) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (lt_irrefl _ h).elim
    · rfl
    · exact (Fin.not_lt_zero _ h).elim
    · exact hA.1 _ _ (Fin.succ_lt_succ_iff.mp h)
  · intro i
    cases i using Fin.cases
    · rfl
    · exact hA.2 _

/-- A unit corner, zero first column and upper Borel tail give an upper Borel matrix. -/
theorem upperBorel {a : R} (ha : IsUnit a) (b : Fin n → R)
    {A : Matrix (Fin n) (Fin n) R} (hA : InUpperBorel A) :
    InUpperBorel (matrix a b 0 A) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (lt_irrefl _ h).elim
    · exact (Fin.not_lt_zero _ h).elim
    · rfl
    · exact hA.1 _ _ (Fin.succ_lt_succ_iff.mp h)
  · intro i
    cases i using Fin.cases
    · exact ha
    · exact hA.2 _

/-- Place a permutation on the tail, fixing the first row and column. -/
def fixedHeadPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (Fin.succ ∘ π)
  invFun := Fin.cases 0 (Fin.succ ∘ π.symm)
  left_inv i := by
    cases i using Fin.cases <;> simp
  right_inv i := by
    cases i using Fin.cases <;> simp

/-- The extended permutation fixes the first coordinate. -/
@[simp] theorem fixedHeadPerm_zero (π : Equiv.Perm (Fin n)) : fixedHeadPerm π 0 = 0 := rfl

/-- The extended permutation acts on the tail by `π`. -/
@[simp] theorem fixedHeadPerm_succ (π : Equiv.Perm (Fin n)) (i : Fin n) :
    fixedHeadPerm π i.succ = (π i).succ := rfl

/-- The block matrix of a permutation block on the tail is the block of the extended permutation. -/
theorem perm (π : Equiv.Perm (Fin n)) :
    matrix (1 : R) 0 0 (permBlock π) = permBlock (fixedHeadPerm π) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [permBlock_apply, Fin.succ_ne_zero, Ne.symm]

end LeadingBlock
end Counting
