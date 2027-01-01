module

public import SchubertCounting.Paper.CountingValuedRootPair
public import SchubertCounting.Paper.CountingSpanTriLift

/-! # The lift of the lower simple shear at parameter one -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- A simple lower shear is upper unitriangular in decreasing order. -/
theorem simpleLowerUnit_rev_order_upperUni {m : ℕ} (i : Fin m) (q : K) :
    IsUpperUni (rowOrderFactor Fin.revPerm (simpleLowerUnit (n := m + 1) i q)).val := by
  let R := permMatrixUnit K (m + 1) Fin.revPerm
  have hR : R * R = 1 := Units.ext permBlock_rev_mul_self
  change IsUpperUni (R⁻¹ * simpleLowerUnit (n := m + 1) i q * R).val
  rw [inv_eq_of_mul_eq_one_right hR]
  change IsUpperUni (permBlock Fin.revPerm *
    shear (letterRight (n := m + 1) i) (letterLeft (n := m + 1) i) q *
      permBlock Fin.revPerm)
  rw [permBlock_mul_shear, Matrix.mul_assoc, permBlock_rev_mul_self, Matrix.mul_one]
  have h : letterLeft (n := m + 1) i < letterRight (n := m + 1) i := by
    simp [letterLeft, letterRight, Fin.lt_def]
  have hr := Fin.rev_lt_rev.mpr h
  refine ⟨(inUpperBorel_shear hr q).1, fun k => ?_⟩
  rw [shear, Matrix.add_apply, Matrix.one_apply_eq, single_apply, ite_eq_right, add_zero]
  rintro ⟨hL, hR⟩
  exact hr.ne (hL.trans hR.symm)

/-- A simple lower shear is lifted by conjugating the upper shear by the adjacent swap. -/
theorem rowLowerLift_simpleLowerUnit_conj (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (i : Fin m) (q : K) :
    rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i q) =
      rowSwapPerm (n := m + 1) ν ψ i * rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i q) *
        rowSwapPerm (n := m + 1) ν ψ i := by
  let P := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)
  let Y := simpleLowerUnit (n := m + 1) i q
  let X := simpleUpperUnit (n := m + 1) i q
  have hP : P * P = 1 := Units.ext (permBlock_adjSwap_mul_self (n := m + 1) i)
  have hRO : InUpperBorel (rowOrderFactor Fin.revPerm Y).val :=
    (simpleLowerUnit_rev_order_upperUni i q).inUpperBorel
  have hPO : rowOrderFactor (adjSwap i) Y = X := by
    change P⁻¹ * Y * P = X
    rw [show Y = P * X * P from simpleLowerUnit_conj (n := m + 1) i q]
    calc
      P⁻¹ * (P * X * P) * P = (P⁻¹ * P) * X * (P * P) := by simp only [mul_assoc]
      _ = X := by rw [inv_mul_cancel, one_mul, hP, mul_one]
  have htri := rowTriangularLift_eq ν ψ Fin.revPerm (adjSwap i) Y hRO
    (by rw [hPO]; exact (simpleUpperUnit_upperUni (n := m + 1) i q).inUpperBorel)
  have hswapInv : (rowSwapPerm (n := m + 1) ν ψ i)⁻¹ = rowSwapPerm (n := m + 1) ν ψ i :=
    inv_eq_of_mul_eq_one_right (rowSwapPerm_mul_self (n := m + 1) ν ψ i)
  change rowTriangularLift ν ψ Fin.revPerm Y = _
  rw [htri, rowTriangularLift, hPO, rowPermutationLift_adjSwap, hswapInv]

/-- The diagonal factor at parameter one has zero values on its diagonal. -/
theorem rowUpperDelta_simpleDiagonal_one (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {n : ℕ} (i : Fin (n - 1)) {h₁ : (1 : K) ≠ 0} (A : Matrix (Fin n) (Fin n) K) :
    rowUpperDelta ν ψ (simpleDiagonalUnit i h₁).val A = 0 := by
  have h (k : Fin n) : val0 ν ((simpleDiagonalUnit i h₁).val k k) = 0 := by
    change val0 ν (diagonal (simpleDiagonalEntries i (1 : K)) k k) = 0
    rw [diagonal_apply_eq]
    unfold simpleDiagonalEntries
    split_ifs <;> simp
  simp [rowUpperDelta, h]

/-- The three unit-shear row corrections satisfy the rank-one tensor identity. -/
theorem rowSwapDelta_simpleUpper_one (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {n : ℕ} (i : Fin (n - 1)) {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) :
    rowSwapDelta ν ψ A i +
      rowSwapDelta ν ψ ((simpleUpperUnit i (1 : K)).val * (permBlock (adjSwap i) * A)) i =
        rowSwapDelta ν ψ ((simpleUpperUnit i (1 : K)).val * A) i := by
  let l := letterLeft i
  let r := letterRight i
  let W := laterRowSpan A r
  let x := clearRow W (A.row l)
  let y := clearRow W (A.row r)
  let d := ψ (bottomPivotValue ν A l + bottomPivotValue ν A r)
  let a := ψ (leadingRowValue ν x)
  let b := ψ (leadingRowValue ν y)
  let c := ψ (leadingRowValue ν (x + y))
  have hr := row_not_mem_laterRowSpan hA r
  have hl := row_not_mem_laterRowSpan hA l
  rw [laterRowSpan_letterLeft] at hl
  have hxl : A.row l ∉ W := fun h => hl (Submodule.mem_sup_left h)
  have hx : x ≠ 0 := mt clearRow_eq_zero_iff.mp hxl
  have hy : y ≠ 0 := mt clearRow_eq_zero_iff.mp hr
  have heq : a = b ∨ b = c ∨ c = a := (leadingRowValue_two_eq ν hx hy).imp
    (congrArg ψ) fun h => h.imp (congrArg ψ) (congrArg ψ)
  let P : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i)
  let X := (simpleUpperUnit i (1 : K)).val
  have hPA : IsUnit (permBlock (adjSwap i) * A) := (permMatrixUnit K n (adjSwap i)).isUnit.mul hA
  have hX := simpleUpperUnit_upperUni i (1 : K)
  have hdX {G : Matrix (Fin n) (Fin n) K} (hG : IsUnit G) (j : Fin n) :
      bottomPivotValue ν ((simpleUpperUnit i (1 : K)).val * G) j = bottomPivotValue ν G j := by
    rw [bottomPivotValue_mul_upper ν hG hX.inUpperBorel, hX.2, val0_one, add_zero]
  change rowSwapDelta ν ψ A i + rowSwapDelta ν ψ (X * (P * A)) i =
    rowSwapDelta ν ψ (X * A) i
  rw [rowSwapDelta_eq_sum ν ψ A i, rowSwapDelta_eq_sum ν ψ (X * (P * A)) i,
    rowSwapDelta_eq_sum ν ψ (X * A) i]
  simp only [X, pairRowValue_simpleUpper_left, pairRowValue_simpleUpper_right]
  simp only [hdX hA, hdX hPA, P, bottomPivotValue_adj_sum ν hA i,
    laterRowSpan_adjSwap A i (letterLeft_ne_letterRight i).symm, row_adjSwap_lower,
      row_adjSwap_upper]
  change (a - b) ⊗ₜ[ℚ] (a + b - d) +
    (ψ (leadingRowValue ν (y + x)) - a) ⊗ₜ[ℚ] (ψ (leadingRowValue ν (y + x)) + a - d) =
      (c - b) ⊗ₜ[ℚ] (c + b - d)
  rw [show y + x = x + y by abel]
  exact rootShearTensor_one a b c d heq

/-- The lower lift at parameter one factors into upper lifts and the simple permutation lift. -/
theorem rowLowerLift_simple_one_factor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {m : ℕ} (i : Fin m) :
    rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i (1 : K)) =
      rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i (1 : K)) *
        rowUpperLift ν ψ (simpleDiagonalUnit (n := m + 1) i (one_ne_zero : (1 : K) ≠ 0)) *
        rowSwapPerm (n := m + 1) ν ψ i *
        rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i (1 : K)) := by
  let P := permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)
  let X := simpleUpperUnit (n := m + 1) i (1 : K)
  let D := simpleDiagonalUnit (n := m + 1) i (one_ne_zero : (1 : K) ≠ 0)
  let Y := simpleLowerUnit (n := m + 1) i (1 : K)
  rw [rowLowerLift_simpleLowerUnit_conj]
  ext p : 1
  obtain ⟨A, t⟩ := p
  apply Prod.ext
  · change P * (X * (P * A)) = X * (D * (P * (X * A)))
    have he : Y = X * D * P * X := by
      simpa only [inv_one] using simpleLowerUnit_factor (n := m + 1) i (one_ne_zero : (1 : K) ≠ 0)
    calc
      _ = Y * A := by
        rw [show Y = P * X * P from simpleLowerUnit_conj (n := m + 1) i 1]; simp only [mul_assoc]
      _ = _ := by rw [he]; simp only [mul_assoc]
  · change t + rowSwapDelta ν ψ A.val i + rowUpperDelta ν ψ X.val (P * A).val +
      rowSwapDelta ν ψ (X * (P * A)).val i =
    t + rowUpperDelta ν ψ X.val A.val + rowSwapDelta ν ψ (X * A).val i +
      rowUpperDelta ν ψ D.val (P * (X * A)).val +
      rowUpperDelta ν ψ X.val (D * (P * (X * A))).val
    have hXzero (G : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
        rowUpperDelta ν ψ X.val G = 0 :=
      rowUpperDelta_upperUni ν ψ (simpleUpperUnit_upperUni (n := m + 1) i (1 : K)) G
    have hDzero (G : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
        rowUpperDelta ν ψ D.val G = 0 :=
      rowUpperDelta_simpleDiagonal_one (n := m + 1) ν ψ i G
    simp only [hXzero, hDzero, add_zero, add_assoc]
    rw [show (X * (P * A)).val = X.val * (P.val * A.val) from rfl,
      show (X * A).val = X.val * A.val from rfl]
    exact congrArg (t + ·) (rowSwapDelta_simpleUpper_one (n := m + 1) ν ψ i A.isUnit)

end Counting
