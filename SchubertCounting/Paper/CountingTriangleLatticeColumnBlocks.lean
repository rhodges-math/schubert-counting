module

public import SchubertCounting.Paper.CountingTriangleLatticeFrames

/-! # The full two-by-two blocks of adjacent column exchanges -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {D : Type*} [DivisionRing D]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- The omission parameter is the reciprocal of the upper clearing ratio, with
the multiplication order indicated by the two pivots. -/
theorem inv_upperColumnRatio_eq (B : U) (i : Fin m) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    (upperColumnRatio B i)⁻¹ = B.val r r * (B.val l r)⁻¹ := by
  simp [upperColumnRatio, _root_.mul_inv_rev]

namespace LowerBruhatForm

end LowerBruhatForm

end Counting
