module

public import SchubertCounting.Paper.CountingFPOptWindowBasis

/-!
# Coefficients of the normalized lifts

Shifting the lifted column by its diagonal order moves degree slot `b` to `b - p_j`.
The sum of the Laurent coefficients is therefore exactly the sum of the selected
window entries. This is the coefficient sum used in the return to original coordinates.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {s l : ℕ} {J : Type*}
  (B : Matrix (Fin s × Fin (2 * l)) J D) (p : Fin s → Fin (2 * l)) (cols : Fin s → J)

/-- A coefficient in the lifted entry is the corresponding original window entry. -/
theorem windowLift_coeff (i j : Fin s) (b : Fin (2 * l)) :
    coeffL (windowLiftBasis B p cols i j) ((b : ℤ) - (p j : ℤ)) = B (i, b) (cols j) := by
  rw [windowLiftBasis, Matrix.of_apply, coeffL_mul_piPow, windowDegree]
  have h := congrFun (winVec_winLift l (B.col (cols j))).1 (i, b)
  rw [winVec_apply] at h
  change coeffL (winLift l (B.col (cols j)) i) ((b : ℤ) - l) = B (i, b) (cols j) at h
  (convert h using 2; omega)

/-- Summing a lifted entry over its degree interval is summing the chosen column's slots. -/
theorem windowLift_coeff_sum (i j : Fin s) :
    (∑ a ∈ Finset.Ico (-(p j : ℤ)) ((2 * l : ℕ) - (p j : ℤ)),
        coeffL (windowLiftBasis B p cols i j) a) =
      ∑ b : Fin (2 * l), B (i, b) (cols j) := by
  symm
  refine Finset.sum_bij (fun b _ => (b : ℤ) - (p j : ℤ)) ?_ ?_ ?_ ?_
  · intro b _
    have hb := b.isLt
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    apply Fin.ext
    omega
  · intro a ha
    have h := Finset.mem_Ico.mp ha
    refine ⟨⟨(a + (p j : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    change (((a + (p j : ℤ)).toNat : ℕ) : ℤ) - (p j : ℤ) = a
    omega
  · exact fun b _ => (windowLift_coeff B p cols i j b).symm

end Counting.OptFP

