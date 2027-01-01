module

public import SchubertCounting.Paper.CountingRecoverLP

/-!
# The program for the enlarged polytope

The column `Ω` is integral (`Counting.omegaZ`, `Counting.omegaZ_cast`), with `0 ≤ Ω_e ≤ N R^N`.
For an enlarged polytope `H` the program is `Counting.qPoly H`: the rows of the
vertices of `𝒬` and the box `|a_i| ≤ R^{N+1}`, `|t| ≤ R^{N+2}`; its objective `(ℓ + 1) t − z a` is
`Counting.lpObj z`.

**Completeness of the program** (`Counting.EnlargedHull.lp_opt`): if
`z ∈ 𝒵_L` for a consistent label `L`, every optimum of the program has `a = W*`. Enlarging `𝒫` to
`𝒬` can only decrease the inner minimum of the objective, and the face agreement gives equality at
`W*`; `W*` lies in the box, so the uniqueness of the maximizer `W*` applies.
-/

@[expose] public section

namespace Counting

open Finset Ellipsoid

variable {n : ℕ}

/-- **The integer column `Ω`**: `Ω_e = ∑_t ω_{e,t} R^{N−1−t}`. -/
noncomputable def omegaZ (n : ℕ) (e : LowerPos n) : ℤ :=
  ∑ t : Fin (numLower n), (if (LowerPos.col (coordIso n t)).val = e.col.val ∧
    (LowerPos.row (coordIso n t)).val ≤ e.row.val then 1 else 0) *
      vecRadix n ^ (numLower n - 1 - t.val)

/-- `Ω` is the column of the parameter costs. -/
theorem omegaZ_cast (e : LowerPos n) : (omegaZ n e : ℚ) = commonCost n e := by
  rw [commonCost, omegaZ]
  simp only [radixRead, LinearMap.coe_mk, AddHom.coe_mk]
  push_cast
  refine sum_congr rfl fun t _ => ?_
  simp only [stdWeight, colInd]

/-- `R ≥ 1`. -/
theorem one_le_vecRadix (n : ℕ) : 1 ≤ vecRadix n := one_le_pow₀ (by omega)

/-- `R ≥ 2N² + 1`. -/
theorem sq_lt_vecRadix (n : ℕ) : 2 * (numLower n : ℤ) ^ 2 < vecRadix n := by
  have h : (2 * (numLower n : ℤ) + 1) ^ 2 ≤ vecRadix n :=
    pow_le_pow_right₀ (by omega) (by omega)
  have h0 : (0 : ℤ) ≤ numLower n := by positivity
  nlinarith

/-- `0 ≤ Ω_e`. -/
theorem omegaZ_nonneg (e : LowerPos n) : 0 ≤ omegaZ n e :=
  sum_nonneg fun t _ => mul_nonneg (by split_ifs <;> norm_num)
    (pow_nonneg (by have := one_le_vecRadix n; omega) _)

/-- `Ω_e ≤ N R^N`. -/
theorem omegaZ_le (e : LowerPos n) : omegaZ n e ≤ numLower n * vecRadix n ^ numLower n := by
  have hR := one_le_vecRadix n
  calc omegaZ n e ≤ ∑ _t : Fin (numLower n), vecRadix n ^ numLower n := by
        refine sum_le_sum fun t _ => ?_
        have : vecRadix n ^ (numLower n - 1 - t.val) ≤ vecRadix n ^ numLower n :=
          pow_le_pow_right₀ hR (by omega)
        have h0 : 0 ≤ vecRadix n ^ (numLower n - 1 - t.val) := by positivity
        split_ifs <;> linarith
    _ = _ := by simp

/-- The objective `(ℓ + 1) t − z a` of the program, scaled by `ℓ + 1`. -/
def lpObj {d : ℕ} (v : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.lastCases (motive := fun _ => ℤ) (d + 1 : ℤ) fun i => -v i

variable {a a' z : Equiv.Perm (Fin n)}

end Counting
