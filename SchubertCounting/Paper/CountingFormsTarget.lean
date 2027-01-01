module

public import SchubertCounting.Paper.CountingFormsBasic

/-!
# The target form and the alternating tensor

For a block matrix `g` and a covector `η` put `P_L = g η` and `P_R = η g`. The target form
is `R_g η = (P_L)_≥ g - g (P_R)_>` (`targetForm`). Over any ring of blocks:

* `targetForm_eq`: the second expression `g (P_R)_≤ - (P_L)_< g`, since `P_L g = g P_R`;
* `targetForm_of_isStrictLowerTri`: for lower `g` the form vanishes on strictly lower `η`, so it
  is independent of the representative of a covector on lower matrices;
* `isLowerTri_targetForm`: for lower `g` the output is lower;
* `targetForm_add_targetAdj`: `(R_g + R_g*) η = (diag P_L) g + g diag P_R`;
* `targetForm_sub_targetAdj`: `R_g - R_g* = π_g`, where `π_g η = r₀(g η) g - g r₀(η g)`
  (`altForm`).

For blocks `Mat_h(R)`, `btr_targetForm_mul` shows that `targetAdj` is the adjoint of `R_g` for
the trace pairing, with `R_g* η = (g η)_≤ g - g (η g)_<`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {α : Type*} {n : ℕ}

section Ring

variable [Ring α]

/-- The target form: `R_g η = (g η)_≥ g - g (η g)_>`. -/
def targetForm (T η : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  projGe (T * η) * T - T * projGt (η * T)

/-- The adjoint of the target form: `R_g* η = (g η)_≤ g - g (η g)_<`. -/
def targetAdj (T η : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  projLe (T * η) * T - T * projLt (η * T)

/-- The alternating tensor on invertible matrices: `π_g η = r₀(g η) g - g r₀(η g)`. -/
def altForm (g η : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  rzero (g * η) * g - g * rzero (η * g)

/-- `M = diag M + M_< + M_>`. -/
theorem projDiag_add_projLt_add_projGt (M : Matrix (Fin n) (Fin n) α) :
    projDiag M + projLt M + projGt M = M := by
  rw [← projLe_eq, projLe_add_projGt]

/-- The two expressions for the target form agree: `R_g η = g (η g)_≤ - (g η)_< g`. -/
theorem targetForm_eq (T η : Matrix (Fin n) (Fin n) α) :
    targetForm T η = T * projLe (η * T) - projLt (T * η) * T := by
  have e1 : projGe (T * η) = T * η - projLt (T * η) := eq_sub_of_add_eq (projGe_add_projLt _)
  have e2 : projGt (η * T) = η * T - projLe (η * T) := eq_sub_of_add_eq' (projLe_add_projGt _)
  rw [targetForm, e1, e2, sub_mul, mul_sub, Matrix.mul_assoc]
  abel

/-- A lower matrix times a strictly lower matrix is strictly lower. -/
theorem IsLowerTri.mul_strict {T η : Matrix (Fin n) (Fin n) α} (hT : IsLowerTri T)
    (hη : IsStrictLowerTri η) : IsStrictLowerTri (T * η) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge i k with h | h
  · rw [hT i k h, zero_mul]
  · rw [hη k j (h.trans hij), mul_zero]

/-- A strictly lower matrix times a lower matrix is strictly lower. -/
theorem IsStrictLowerTri.mul_lower {T η : Matrix (Fin n) (Fin n) α} (hη : IsStrictLowerTri η)
    (hT : IsLowerTri T) : IsStrictLowerTri (η * T) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt i k with h | h
  · rw [hη i k h, zero_mul]
  · rw [hT k j (lt_of_lt_of_le h hij), mul_zero]

/-- Products of lower matrices are lower. -/
theorem IsLowerTri.mul {S T : Matrix (Fin n) (Fin n) α} (hS : IsLowerTri S)
    (hT : IsLowerTri T) : IsLowerTri (S * T) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge i k with h | h
  · rw [hS i k h, zero_mul]
  · rw [hT k j (lt_of_le_of_lt h hij), mul_zero]

/-- Differences of lower matrices are lower. -/
theorem IsLowerTri.sub {S T : Matrix (Fin n) (Fin n) α} (hS : IsLowerTri S)
    (hT : IsLowerTri T) : IsLowerTri (S - T) := fun i j hij => by
  rw [Matrix.sub_apply, hS i j hij, hT i j hij, sub_zero]

/-- The strictly lower part is lower. -/
theorem isLowerTri_projLt (M : Matrix (Fin n) (Fin n) α) : IsLowerTri (projLt M) :=
  fun i j h => by simp [not_lt.mpr h.le]

/-- The upper parts of a strictly lower matrix vanish. -/
theorem IsStrictLowerTri.projGe_eq_zero {M : Matrix (Fin n) (Fin n) α}
    (hM : IsStrictLowerTri M) : projGe M = 0 := by
  ext i j
  by_cases h : i ≤ j
  · simp [h, hM i j h]
  · simp [h]

/-- The strictly upper part of a strictly lower matrix vanishes. -/
theorem IsStrictLowerTri.projGt_eq_zero {M : Matrix (Fin n) (Fin n) α}
    (hM : IsStrictLowerTri M) : projGt M = 0 := by
  ext i j
  by_cases h : i < j
  · simp [h, hM i j h.le]
  · simp [h]

/-- For lower `g`, `R_g` vanishes on strictly lower covectors: it is independent of the
representative of a covector on lower matrices. -/
theorem targetForm_of_isStrictLowerTri {T η : Matrix (Fin n) (Fin n) α} (hT : IsLowerTri T)
    (hη : IsStrictLowerTri η) : targetForm T η = 0 := by
  rw [targetForm, (hT.mul_strict hη).projGe_eq_zero, (hη.mul_lower hT).projGt_eq_zero,
    Matrix.zero_mul, Matrix.mul_zero, sub_zero]

/-- For lower `g`, the output of `R_g` is lower (by the second expression for the target form). -/
theorem isLowerTri_targetForm {T : Matrix (Fin n) (Fin n) α} (hT : IsLowerTri T)
    (η : Matrix (Fin n) (Fin n) α) : IsLowerTri (targetForm T η) := by
  rw [targetForm_eq]
  exact (hT.mul (isLowerTri_projLe _)).sub ((isLowerTri_projLt _).mul hT)

/-- The symmetric sum: `(R_g + R_g*) η = (diag P_L) g + g diag P_R`. -/
theorem targetForm_add_targetAdj (T η : Matrix (Fin n) (Fin n) α) :
    targetForm T η + targetAdj T η =
      projDiag (T * η) * T + T * projDiag (η * T) := by
  have eA : projGt (T * η) = T * η - projDiag (T * η) - projLt (T * η) := by
    rw [sub_sub]; exact eq_sub_of_add_eq' (projDiag_add_projLt_add_projGt _)
  have eB : projGt (η * T) = η * T - projDiag (η * T) - projLt (η * T) := by
    rw [sub_sub]; exact eq_sub_of_add_eq' (projDiag_add_projLt_add_projGt _)
  rw [targetForm, targetAdj, projGe_eq, projLe_eq, eA, eB]
  simp only [add_mul, sub_mul, mul_sub, Matrix.mul_assoc]
  abel

/-- The alternating part: `R_g - R_g* = π_g`. -/
theorem targetForm_sub_targetAdj (T η : Matrix (Fin n) (Fin n) α) :
    targetForm T η - targetAdj T η = altForm T η := by
  have eB : projGt (η * T) = η * T - projDiag (η * T) - projLt (η * T) := by
    rw [sub_sub]; exact eq_sub_of_add_eq' (projDiag_add_projLt_add_projGt _)
  rw [targetForm, targetAdj, altForm, rzero_eq, rzero, eB]
  simp only [sub_mul, mul_sub]
  abel

end Ring

section Trace

variable {R : Type*} [CommRing R] {h : ℕ}

/-- `R_g*` is the adjoint of `R_g` for the trace pairing:
`tr ((R_g η) η') = tr (η (R_g* η'))`. -/
theorem btr_targetForm_mul (T η η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (targetForm T η * η') = btr (η * targetAdj T η') := by
  rw [targetForm, targetAdj, sub_mul, mul_sub, btr_sub, btr_sub]
  congr 1
  · rw [Matrix.mul_assoc, btr_projGe_mul, Matrix.mul_assoc, btr_mul_comm, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, btr_mul_comm, Matrix.mul_assoc, btr_projGt_mul, Matrix.mul_assoc]

end Trace

end Counting
