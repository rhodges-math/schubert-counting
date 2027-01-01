module

public import SchubertCounting.Paper.CountingProbePairCodeWin

/-!
# The matrix tested at `α = 0` is `pairMat0`

* `pairPencil_zero_eq`: `A_0(S_X, S_Y)` is the constant series of `initMat C S_X S_Y`.
* `initMat_eq_pairMat0`: **`initMat` is the initial matrix `pairMat0` of the run**.
* `tblRun_start`: the start of the run is the order and window of `initTable`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

variable {K : Type} [Field K] {mF mG t p q : ℕ}

/-- **`A_0(S_X, S_Y)` is the constant series of `initMat`.** -/
theorem pairPencil_zero_eq (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    pairPencil C 0 SX SY = (initMat C SX SY).map MNSeries.C := by
  refine Matrix.ext fun ⟨⟨r, x⟩, y⟩ ⟨⟨r', x'⟩, y'⟩ => ?_
  have hA : ∀ z : K, algebraMap K (Laur K) z = MNSeries.C z := fun _ => rfl
  simp only [pairPencil, tensMat, fixedXPencil, fixedXCoeffs, passiveXCoeffs,
    Matrix.submatrix_apply, pairIndex, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.symm_apply_apply, OrderPrice.valuedCoefficients, Matrix.map_apply, Matrix.of_apply,
    Fintype.sum_option, initMat, optLetter, Option.elim, Option.map, Pi.zero_apply, piPow_zero,
    mul_one, Matrix.one_apply, map_add, map_mul, map_sum, hA]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

/-- **`initMat` is the initial matrix `pairMat0` of the run**, the coefficient of `π^0` of
`A_0(S_X, S_Y)`. -/
theorem initMat_eq_pairMat0 (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    initMat C SX SY = pairMat0 C SX SY := by
  refine Matrix.ext fun a b => ?_
  rw [pairMat0, laurCoeffMat, Matrix.map_apply, pairPencil_zero_eq, Matrix.map_apply, coeffL_C]
  rfl

/-- **The start of the run** is the order and window of `initTable`. -/
theorem tblRun_start (B : Matrix (Fin p × Fin q) (Fin p × Fin q) K) (k : ℕ) :
    ((0 : ℤ), initWindow B k) = ((initTable B k).ord, tblWin (initTable B k) k) := by
  rw [initWindow_eq]
  rfl

end Counting.ProbePair
