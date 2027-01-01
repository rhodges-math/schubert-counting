module

public import SchubertCounting.Paper.CountingOrderInterpFractions
public import Mathlib.RingTheory.Polynomial.Opposites
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Tactic.NoncommRing

/-! # Clearing the signed digits in the defining pencil

Encode a signed digit by its successor in Fin 3. Multiplying the affine pencil by
the polynomial variable gives a quadratic pencil and clears the only negative power.
-/

@[expose] public section

namespace Counting

open Matrix Polynomial

variable {F E J : Type*} [DivisionRing F] [DivisionRing E] [Fintype J]

/-- Multiply the defining pencil by the central variable before choosing a fraction. -/
noncomputable def sampleDigitPencil {s : ℕ} (C : Option J → Matrix (Fin s) (Fin s) F)
    (digit : J → Fin 3) : Matrix (Fin s) (Fin s) F[X] :=
  fun i j => monomial 1 (C none i j) + ∑ t, monomial (digit t).val (C (some t) i j)

/-- The uncleared pencil evaluated at a nonzero value of the central variable. -/
def sampleDigitPencilAt {s : ℕ} (C : Option J → Matrix (Fin s) (Fin s) F)
    (digit : J → Fin 3) (φ : F →+* E) (z : E) : Matrix (Fin s) (Fin s) E :=
  fun i j => φ (C none i j) + ∑ t, φ (C (some t) i j) * z ^ (((digit t).val : ℤ) - 1)

private theorem sampleZPow_succ (z : E) (hz : z ≠ 0) (n : ℕ) :
    z ^ ((n : ℤ) - 1) * z = z ^ n := by
  calc
    _ = z ^ ((n : ℤ) - 1) * z ^ (1 : ℤ) := by rw [zpow_one]
    _ = z ^ n := by rw [← zpow_add₀ hz, sub_add_cancel, zpow_natCast]

/-- The cleared pencil is the evaluated pencil multiplied by the variable on the diagonal. -/
theorem sampleDigitPencil_eval {s : ℕ} (C : Option J → Matrix (Fin s) (Fin s) F)
    (digit : J → Fin 3) (φ : F →+* E) (z : E) (hz : z ≠ 0)
    (ev : F[X] →+* E) (hC : ∀ a, ev (Polynomial.C a) = φ a) (hX : ev X = z) :
    (sampleDigitPencil C digit).map ev =
      sampleDigitPencilAt C digit φ z * diagonal (fun _ => z) := by
  ext i j
  rw [Matrix.map_apply, Matrix.mul_diagonal]
  unfold sampleDigitPencil sampleDigitPencilAt
  rw [map_add, map_sum, add_mul, Finset.sum_mul]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul ev, map_pow ev, hC, hX, pow_one]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [mul_assoc, sampleZPow_succ z hz]

end Counting
