module

public import SchubertCounting.Paper.CountingProbePairRunIter
public import SchubertCounting.Paper.CountingOrderPriceCentralLaur

/-!
# The invertibility test at `α = 0` and the initial tables (proof of Theorem 6.12)

At `α = 0` the matrix `A_0(S_X, S_Y)` of (8.28) has entries in `K`: it is the constant series of
the matrix `pairMat0 C S_X S_Y` over `K`. Hence `A_0(S_X, S_Y)` is invertible over `K((π))`
exactly when `pairMat0` is invertible over `K`, and then its inverse is the constant series of
the inverse over `K`. For each nonzero block of that inverse, the stored minimum entry order is
`d = 0` and the stored coefficients are the block itself followed by `k - 1` zero matrices.

* `pairMat0`, `pairPencil_zero`: `A_0(S_X, S_Y)` over `K`.
* `isUnit_pairPencil_zero`, `inverse_pairPencil_zero`: invertibility and inverse over `K`.
* `initTable`, `isTable_init`: the initial table of a nonzero block.
* `runBlock_zero`: the blocks of `A_0(S_X, S_Y)⁻¹` are constant.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

noncomputable section

variable {K : Type} [Field K] {mF mG t p q : ℕ}

/-- **`A_0(S_X, S_Y)` over `K`**: the coefficients of `π^0` of the entries of (8.28) at `α = 0`. -/
def pairMat0 (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) K :=
  laurCoeffMat (pairPencil C 0 SX SY) 0

/-- A series in the image of `K` is the constant series of its coefficient of `π^0`. -/
private theorem eq_C_coeff {x : Laur K} (hx : x ∈ (MNSeries.C : K →+* Laur K).range) :
    x = MNSeries.C (coeffL x 0) := by
  obtain ⟨y, rfl⟩ := hx
  rw [coeffL_C, ite_eq_left rfl]

/-- **`A_0(S_X, S_Y)` has entries in `K`**: it is the constant series of `pairMat0`. -/
theorem pairPencil_zero (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    pairPencil C 0 SX SY = (pairMat0 C SX SY).map MNSeries.C := by
  let S := (MNSeries.C : K →+* Laur K).range
  have hk (x : K) : algebraMap K (Laur K) x ∈ S := ⟨x, rfl⟩
  have hv (l : Option (Fin mF ⊕ Fin mG)) (x y : Fin t) :
      OrderPrice.valuedCoefficients C 0 l x y ∈ S := by
    refine ⟨C l x y, ?_⟩
    simp only [OrderPrice.valuedCoefficients, Matrix.map_apply]
    rcases l with _ | l <;> simp [piPow_zero]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, pairMat0, laurCoeffMat, Matrix.map_apply]
  refine eq_C_coeff ?_
  simp only [pairPencil, tensMat, fixedXPencil, fixedXCoeffs, Matrix.submatrix_apply]
  refine Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ (hk _)
  rcases l with _ | l
  · simp only [passiveXCoeffs, Matrix.of_apply]
    exact Subring.sum_mem _ fun l' _ => Subring.mul_mem _ (hv _ _ _) ⟨_, rfl⟩
  · simp only [passiveXCoeffs, Matrix.of_apply]
    split_ifs
    · exact hv _ _ _
    · exact Subring.zero_mem _

/-- **The invertibility test at `α = 0` is over `K`**: `A_0(S_X, S_Y)` is invertible over
`K((π))` exactly when `pairMat0` is invertible over `K`. -/
theorem isUnit_pairPencil_zero (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    IsUnit (pairPencil C 0 SX SY) ↔ IsUnit (pairMat0 C SX SY) := by
  rw [pairPencil_zero]
  exact OrderPrice.isUnit_matrix_map_divisionRing (MNSeries.C : K →+* Laur K) _

/-- **The inverse at `α = 0`** is the constant series of the inverse over `K`. -/
theorem inverse_pairPencil_zero (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K)
    (hP : IsUnit (pairMat0 C SX SY)) :
    Ring.inverse (pairPencil C 0 SX SY) = (Ring.inverse (pairMat0 C SX SY)).map MNSeries.C := by
  rw [pairPencil_zero, ← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse]
  refine Matrix.inv_eq_left_inv ?_
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP), map_one]

/-- The `(r, c)` block of `A_0(S_X, S_Y)⁻¹` is the constant series of the `(r, c)` block of the
inverse of `pairMat0`. -/
theorem pqBlock_zero (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K)
    (hP : IsUnit (pairMat0 C SX SY)) (r c : Fin t) :
    pqBlock (Ring.inverse (pairPencil C 0 SX SY)) r c =
      (pqBlock (Ring.inverse (pairMat0 C SX SY)) r c).map MNSeries.C := by
  rw [inverse_pairPencil_zero C SX SY hP]
  rfl

section Tables

variable {ι : Type*} [Fintype ι]

/-- **The initial table** of a constant block `B` with `k` coefficients: order `0`, then `B`
followed by `k - 1` zero matrices. -/
def initTable (B : Matrix ι ι K) (k : ℕ) : PTable K ι :=
  ⟨0, List.ofFn fun j : Fin k => if j.val = 0 then B else 0⟩

/-- **The initial table is a table** of the constant series of a nonzero block `B`. -/
theorem isTable_init {B : Matrix ι ι K} (hB : B ≠ 0) (k : ℕ) :
    IsTable k (initTable B k) (B.map MNSeries.C) := by
  have hc (n : ℤ) : laurCoeffMat (B.map MNSeries.C) n = if n = 0 then B else 0 := by
    refine Matrix.ext fun x y => ?_
    simp only [laurCoeffMat, Matrix.map_apply, coeffL_C]
    split_ifs <;> rfl
  refine ⟨by simp [initTable], ?_, fun j hj => ?_⟩
  · have h0 : (initTable B k).ord = 0 := rfl
    rw [h0]
    refine (minOrd_eq_iff_coeff _ _).mpr ⟨fun n hn => ?_, ?_⟩
    · rw [hc, ite_eq_right hn.ne]
    · rw [hc, ite_eq_left rfl]
      exact hB
  · change (List.ofFn fun j : Fin k => if j.val = 0 then B else 0).getD j 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn, hc]
    change (if j = 0 then B else 0) = if ((0 : ℤ) + j) = 0 then B else 0
    by_cases h : j = 0
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

end Tables

end

end Counting.ProbePair
