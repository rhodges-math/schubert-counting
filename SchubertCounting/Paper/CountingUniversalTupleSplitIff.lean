module

public import SchubertCounting.Paper.CountingUniversalTupleSplitBound

/-! # The fixed and ordinary generic split fullness tests coincide -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {D F J : Type*} [DivisionRing D] [Field F] [Fintype J] [DecidableEq J] [Nonempty J]
variable {a l h bound : ℕ}

/-- A singular formal pencil has a shrinking right space. -/
theorem foldedShrink_of_magnus_singular
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) D)
    (hC : ¬ IsUnit (evalDivisionPencil MNSeries.C C magnusLetter)) :
    ∃ U : Submodule Dᵐᵒᵖ (Fin a → D), finrank Dᵐᵒᵖ (imgSum C U) < finrank Dᵐᵒᵖ U := by
  have hN : 0 < rightNullity (evalDivisionPencil MNSeries.C C magnusLetter) :=
    Nat.pos_of_ne_zero (mt (isUnit_iff_rightNullity_eq_zero _).mpr hC)
  have hM := letterNullity_series (0 : Fin l → ℤ) C
  obtain ⟨U, hU⟩ := hM.1
  refine ⟨U, ?_⟩
  have hNz : (0 : ℤ) < rightNullity (evalDivisionPencil MNSeries.C C magnusLetter) := by
    exact_mod_cast hN
  change (rightNullity (evalDivisionPencil MNSeries.C C magnusLetter) : ℤ) =
    (finrank Dᵐᵒᵖ U : ℤ) - finrank Dᵐᵒᵖ (imgSum C U) at hU
  rw [hU] at hNz
  exact_mod_cast sub_pos.mp hNz

/-- The fixed split evaluation is full exactly when the ordinary generic split
evaluation is full at any positive multiple of its size. -/
theorem foldedSplit_generic_iff_fixed (ρ : D →+* Matrix J J F)
    (Y : Fin l → Matrix (Fin h) (Fin h) F)
    (hY : FixedJoin.SplitPreservesFullness ρ (optLetter Y) bound) (ha : a ≤ bound)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) D)
    {u : ℕ} (hh : 0 < h) (hu : 0 < u) :
    IsUnit (flatMat (evalPencilR (fun i => FixedJoin.splitCoeffs ρ (C i))
        (genMatrix F l (h * u)))) ↔
      IsUnit (divisionPencilTensor (RingHom.id F) (fun i => FixedJoin.splitCoeffs ρ (C i))
        (optLetter Y)) := by
  constructor
  · intro hGeneric
    apply hY ha C
    by_contra hC
    obtain ⟨U, hU⟩ := foldedShrink_of_magnus_singular C hC
    exact foldedSplit_generic_singular_of_shrink ρ C U hU (Nat.mul_pos hh hu) hGeneric
  · exact foldedOrdinary_generic_multiples _ Y u

end Counting
