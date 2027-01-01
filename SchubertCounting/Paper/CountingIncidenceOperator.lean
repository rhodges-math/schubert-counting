module

public import SchubertCounting.Paper.CountingFormulaSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The incidence operator and its support square

Column operations act on the left in the incidence operator. Their coefficients
are the entries of the inverse chart evaluated over the opposite ring.
The submatrix on the allowed positions has a polynomial inverse because its
strictly triangular part moves entries farther from the diagonal.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix MulOpposite BruhatIntervals.TypeA

variable {n : ℕ} {z : Equiv.Perm (Fin n)}

section Ring

variable {R : Type*} [Ring R]

/-- The coefficients of the inverse chart when column updates multiply on the left. -/
def columnCoeffs (a z : Equiv.Perm (Fin n)) (y : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => unop (shearXInv a z (op ∘ y) i j)

/-- The incidence operator when the two coefficient matrices act on the left. -/
def entries (X Y : Matrix (Fin n) (Fin n) R) :
    Matrix (LowerPos n) (AllowedPos z) R :=
  fun e f => X e.row f.1.row * Y f.1.col e.col

/-- The incidence operator with left row updates and left column updates. -/
def operator (a a' z : Equiv.Perm (Fin n)) (x y : ℕ → R) :
    Matrix (LowerPos n) (AllowedPos z) R :=
  entries (shearX a z x) (columnCoeffs a' z y)

/-- Changing coefficients commutes with the inverse chart for column updates. -/
theorem columnCoeffs_map {S : Type*} [Ring S] (φ : R →+* S)
    (a z : Equiv.Perm (Fin n)) (y : ℕ → R) :
    (columnCoeffs a z y).map φ = columnCoeffs a z (φ ∘ y) := by
  have h := shearListInv_map (RingHom.op φ) 1 (insertionWord a) (scanChoices a z) (op ∘ y)
  ext i j
  exact congrArg unop (congrFun (congrFun h i) j)

/-- Changing coefficients commutes with the incidence operator. -/
theorem operator_map {S : Type*} [Ring S] (φ : R →+* S)
    (a a' z : Equiv.Perm (Fin n)) (x y : ℕ → R) :
    (operator a a' z x y).map φ = operator a a' z (φ ∘ x) (φ ∘ y) := by
  ext e f
  simp only [operator, entries, map_apply, map_mul]
  congr 1
  · exact congrFun (congrFun (shearList_map φ 1 (insertionWord a) (scanChoices a z) x)
      e.row) f.1.row
  · exact congrFun (congrFun (columnCoeffs_map φ a' z y) f.1.col) e.col

/-- The coefficients for column updates are lower unitriangular. -/
theorem columnCoeffs_lowerUni {a : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (y : ℕ → R) :
    IsLowerUni (columnCoeffs a z y) := by
  have h := isLowerUni_shearXInv hz (op ∘ y)
  exact ⟨fun i j hij => congrArg unop (h.1 i j hij), fun i => congrArg unop (h.2 i)⟩

/-- Restriction to the rows in the support of the lower triangular stabilizer. -/
def supportSquare (X Y : Matrix (Fin n) (Fin n) R) :
    Matrix (AllowedPos z) (AllowedPos z) R :=
  (entries X Y).submatrix Subtype.val id

/-- Distance of an allowed position from the diagonal. -/
def depth (e : AllowedPos z) : ℕ := e.1.row.val - e.1.col.val

/-- The off-diagonal part of the support square raises the distance from the diagonal. -/
theorem supportSquare_subdiag {X Y : Matrix (Fin n) (Fin n) R}
    (hX : IsLowerUni X) (hY : IsLowerUni Y) (e f : AllowedPos z)
    (h : depth e ≤ depth f) :
    (1 - supportSquare X Y : Matrix (AllowedPos z) (AllowedPos z) R) e f = 0 := by
  rw [Matrix.sub_apply, Matrix.one_apply]
  change (if e = f then 1 else 0) - X e.1.row f.1.row * Y f.1.col e.1.col = 0
  by_cases hef : e = f
  · subst f
    simp [hX.2, hY.2]
  rw [ite_eq_right hef, zero_sub, neg_eq_zero]
  by_cases hr : e.1.row < f.1.row
  · rw [hX.1 _ _ hr, zero_mul]
  by_cases hc : f.1.col < e.1.col
  · rw [hY.1 _ _ hc, mul_zero]
  exfalso
  apply hef
  have he := e.1.col_le_row
  have hf := f.1.col_le_row
  simp only [depth, Fin.lt_def, Fin.le_def] at h hr hc he hf
  exact Subtype.ext (LowerPos.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private theorem pow_apply_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (B : Matrix ι ι R) (hB : ∀ i j, d i ≤ d j → B i j = 0) :
    ∀ (k : ℕ) (i j : ι), d i < d j + k → (B ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne]
    intro heq
    subst j
    omega
  | succ k ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hil : d i ≤ d l
    · rw [hB _ _ hil, zero_mul]
    · rw [ih l j (by omega), mul_zero]

/-- The strict part has nilpotence index at most the number of rows of the flags. -/
theorem supportSquare_pow {X Y : Matrix (Fin n) (Fin n) R}
    (hX : IsLowerUni X) (hY : IsLowerUni Y) :
    (1 - supportSquare X Y : Matrix (AllowedPos z) (AllowedPos z) R) ^ n = 0 := by
  ext e f
  rw [Matrix.zero_apply]
  exact pow_apply_eq_zero depth _ (supportSquare_subdiag hX hY) _ _ _ (by
    have := e.1.row.isLt
    simp only [depth]
    omega)

/-- The inverse of the support square as a finite geometric sum. -/
def supportInverse (X Y : Matrix (Fin n) (Fin n) R) :
    Matrix (AllowedPos z) (AllowedPos z) R :=
  ∑ i ∈ Finset.range n, (1 - supportSquare X Y) ^ i

/-- The support square times its polynomial inverse is the identity. -/
theorem supportSquare_mul_inverse {X Y : Matrix (Fin n) (Fin n) R}
    (hX : IsLowerUni X) (hY : IsLowerUni Y) :
    (supportSquare X Y : Matrix (AllowedPos z) (AllowedPos z) R) * supportInverse X Y = 1 := by
  let B : Matrix (AllowedPos z) (AllowedPos z) R := 1 - supportSquare X Y
  have hB : B ^ n = 0 := supportSquare_pow hX hY
  have h : (supportSquare X Y : Matrix (AllowedPos z) (AllowedPos z) R) = -(B - 1) := by
    simp [B]
  change supportSquare X Y * (∑ i ∈ Finset.range n, B ^ i) = 1
  rw [h, neg_mul, mul_geom_sum, hB, zero_sub, neg_neg]

/-- The polynomial inverse times the support square is the identity. -/
theorem supportInverse_mul_square {X Y : Matrix (Fin n) (Fin n) R}
    (hX : IsLowerUni X) (hY : IsLowerUni Y) :
    (supportInverse X Y : Matrix (AllowedPos z) (AllowedPos z) R) * supportSquare X Y = 1 := by
  let B : Matrix (AllowedPos z) (AllowedPos z) R := 1 - supportSquare X Y
  have hB : B ^ n = 0 := supportSquare_pow hX hY
  have h : (supportSquare X Y : Matrix (AllowedPos z) (AllowedPos z) R) = -(B - 1) := by
    simp [B]
  change (∑ i ∈ Finset.range n, B ^ i) * supportSquare X Y = 1
  rw [h, mul_neg, geom_sum_mul, hB, zero_sub, neg_neg]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- In the commutative specialization, column updates have their ordinary coefficients. -/
theorem columnCoeffs_eq (a z : Equiv.Perm (Fin n)) (y : ℕ → R) :
    columnCoeffs a z y = shearXInv a z y := by
  let f : R →+* Rᵐᵒᵖ := (RingHom.id R).toOpposite (fun x y => mul_comm x y)
  have h := shearListInv_map f 1 (insertionWord a) (scanChoices a z) y
  ext i j
  exact (congrArg unop (congrFun (congrFun h i) j)).symm

/-- Specializing to commuting coefficients gives the scalar incidence matrix. -/
theorem operator_eq_paramMatrix (a a' z : Equiv.Perm (Fin n)) {d : ℕ} (q : Fin d → R) :
    operator a a' z (xPart (paramCount a z) q) (yPart (paramCount a z) q) =
      paramMatrix a a' z q := by
  rw [operator, columnCoeffs_eq]
  rfl

/-- The support square over a commutative ring has determinant one. -/
theorem det_supportSquare {X Y : Matrix (Fin n) (Fin n) R}
    (hX : IsLowerUni X) (hY : IsLowerUni Y) :
    (supportSquare X Y : Matrix (AllowedPos z) (AllowedPos z) R).det = 1 := by
  let A : Matrix (AllowedPos z) (AllowedPos z) R := supportSquare X Y
  have htri : A.BlockTriangular (fun e => OrderDual.toDual (depth e)) := by
    intro e f hf
    have h : depth e < depth f := hf
    have hne : e ≠ f := fun eq => (eq ▸ h).false
    simpa [A, Matrix.sub_apply, Matrix.one_apply_ne hne] using
      supportSquare_subdiag hX hY e f h.le
  change A.det = 1
  rw [htri.det]
  apply Finset.prod_eq_one
  intro a _
  suffices A.toSquareBlock (fun e => OrderDual.toDual (depth e)) a = 1 by rw [this, det_one]
  ext i j
  have h := supportSquare_subdiag hX hY i.1 j.1
    (show depth i.1 ≤ depth j.1 from le_of_eq (i.2.trans j.2.symm))
  have heq : i.1 = j.1 ↔ i = j := ⟨Subtype.ext, congrArg Subtype.val⟩
  simp only [Matrix.sub_apply, sub_eq_zero] at h
  simpa [Matrix.toSquareBlock_def, Matrix.one_apply, A, heq] using h.symm

end CommRing

end Counting.Incidence
