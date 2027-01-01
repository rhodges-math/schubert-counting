module

public import SchubertCounting.Paper.CountingResidueChartEquations

/-! # Expansion in the selected anchor columns -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type*}
  [Field k] [Field K] [Algebra k K]

local notation "σ" => Fin (numParams a a' z)

/-- Each entry of the inverse-incidence chart matrix is the evaluated Cramer ratio. -/
theorem anchor_incidence_coordinate_eq_cramer (L : Label n (numParams a a' z)) (q : σ → K)
    (e : LowerPos n) (j : AllowedPos z) :
    let M := paramMatrix a a' z q
    (M * (M.submatrix (anchorRows z L) id)⁻¹) e j =
      aeval q (cramerNumOver a a' z k L e j) / aeval q (anchorDetOver a a' z k L) := by
  dsimp only
  rw [aeval_cramerNumOver, aeval_anchorDetOver, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

end Counting
