import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-! # A rank-one update over a division ring

Let `B (I - X) = I` and `Z (I - X (I + v u)) = I` over a division ring, with `u v = 0`, and put
`r = u B v ≠ 1`. Then `u Z v = r (1 - r)⁻¹` (`SkewFields.rankOne_update`). Row and column
vectors are matrices with one row or one column. The proof uses that a one-sided inverse of a
square matrix over a division ring is two-sided.
-/

namespace SkewFields

open Matrix

variable {D σ : Type*} [DivisionRing D] [Fintype σ] [DecidableEq σ]

/-- **Rank-one update**: `u Z v = r (1 - r)⁻¹` for `r = u B v`. -/
theorem rankOne_update {B Z X : Matrix σ σ D} {col : Matrix σ Unit D} {row : Matrix Unit σ D}
    (hB : B * (1 - X) = 1) (hZ : Z * (1 - X * (1 + col * row)) = 1) (hrc : row * col = 0)
    (hr : (row * B * col) () () ≠ 1) :
    (row * Z * col) () () = (row * B * col) () () * (1 - (row * B * col) () ())⁻¹ := by
  simp only [Matrix.mul_assoc] at hr ⊢
  have hB' : (1 - X) * B = 1 := mul_eq_one_comm.mp hB
  have hBX : B * X = B - 1 := by
    have := hB; rw [Matrix.mul_sub, Matrix.mul_one] at this; rw [← this]; abel
  have hZB : Z = B + Z * (X * (col * (row * B))) := by
    have e : Z * ((1 - X * (1 + col * row)) * B) = B := by
      rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
    have e' : (1 - X * (1 + col * row)) * B = 1 - X * (col * (row * B)) := by
      rw [Matrix.mul_add, Matrix.mul_one, sub_add_eq_sub_sub, Matrix.sub_mul, hB',
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e', Matrix.mul_sub, Matrix.mul_one] at e
    calc Z = (Z - Z * (X * (col * (row * B)))) + Z * (X * (col * (row * B))) :=
          (sub_add_cancel _ _).symm
      _ = B + Z * (X * (col * (row * B))) := by rw [e]
  have hrc' : row * ((B - 1) * col) = row * (B * col) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hrc, sub_zero]
  set K := Z * (X * col) with hKdef
  have hK : K = (B - 1) * col + K * (row * (B * col)) := by
    calc K = (B + Z * (X * (col * (row * B)))) * (X * col) := by rw [hKdef, ← hZB]
      _ = (B * X) * col + K * (row * ((B * X) * col)) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc, hKdef]
      _ = (B - 1) * col + K * (row * (B * col)) := by rw [hBX, hrc']
  set Rm := row * (B * col) with hRm
  set r := Rm () ()
  have hR : Rm = Matrix.of fun _ _ => r := by
    ext a b; cases a; cases b; rfl
  have h1r : (1 : D) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  set E : Matrix Unit Unit D := Matrix.of fun _ _ => (1 - r)⁻¹ with hEdef
  have hE : (1 - Rm) * E = 1 := by
    ext a b; cases a; cases b
    simp [hR, hEdef, mul_apply, sub_apply, one_apply, mul_inv_cancel₀ h1r]
  have hKE : K = (B - 1) * col * E := by
    have e : K * (1 - Rm) = (B - 1) * col := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      nth_rewrite 1 [hK]
      abel
    calc K = K * ((1 - Rm) * E) := by rw [hE, Matrix.mul_one]
      _ = (B - 1) * col * E := by rw [← Matrix.mul_assoc, e]
  have hfin : row * (Z * col) = Rm + Rm * (E * Rm) := by
    have e₁ : row * (Z * col) = Rm + (row * K) * Rm := by
      conv_lhs => rw [hZB]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hKdef, hRm]
    have e₂ : row * K = Rm * E := by
      rw [hKE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc row, hrc']
    rw [e₁, e₂, Matrix.mul_assoc]
  rw [hfin, hR]
  simp only [add_apply, mul_apply, Finset.univ_unique, Finset.sum_singleton, hEdef, of_apply]
  have : r * (1 - r)⁻¹ = r * (1 - r)⁻¹ * ((1 - r) + r) := by rw [sub_add_cancel, mul_one]
  rw [this, mul_add, mul_assoc r (1 - r)⁻¹ (1 - r), inv_mul_cancel₀ h1r, mul_one, mul_assoc]

end SkewFields
