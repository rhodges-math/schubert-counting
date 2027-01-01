module

public import SchubertCounting.Paper.CountingOrderPriceCentralAffine

/-! # Signed costs and generic fullness -/

@[expose] public section

namespace Counting.OrderPrice

open GaussSeries Incidence Matrix SkewFields

noncomputable section

variable {k : Type*} [Field k] {g r : ℕ}
local notation "J" => (Fin g ⊕ Fin r)

/-- Signed letter costs preserve generic fullness, including singular pencils. -/
theorem twoGroupCosted_full_iff {s : Type*} [Fintype s] [DecidableEq s]
    (C : Option J → Matrix s s k) (cost : J → ℤ) :
    IsUnit (twoGroupCostedPencil C cost) ↔
      IsUnit (evalDivisionPencil TwoGroupField.const C TwoGroupField.letter) := by
  classical
  let mon (j : J) : J →₀ ℕ := Finsupp.single j 1
  let A := centralAffinePencil C mon
  have hOrder (z : J → ℤ) :
      detOrder ((weightedCentralFraction (gaussCosts z)).mapMatrix A) =
        detOrder (twoGroupCostedPencil C z) := by
    have hCost : gaussCosts z ∘ mon = z := by
      funext i
      simp only [Function.comp_apply, mon, gaussCosts_single, one_nsmul]
    exact (detOrder_weightedCentralAffine C mon (gaussCosts z)).trans
      (congrArg (fun cost => detOrder (twoGroupCostedPencil C cost)) hCost)
  have hUnit (z : J → ℤ) : IsUnit (twoGroupCostedPencil C z) ↔ IsUnit A := by
    apply not_iff_not.mp
    calc
      ¬ IsUnit (twoGroupCostedPencil C z) ↔ detOrder (twoGroupCostedPencil C z) = ⊤ :=
        detOrder_eq_top_iff.symm
      _ ↔ detOrder ((weightedCentralFraction (gaussCosts z)).mapMatrix A) = ⊤ :=
        Iff.of_eq (congrArg (fun b : WithTop ℤ => b = ⊤) (hOrder z).symm)
      _ ↔ ¬ IsUnit A := detOrder_eq_top_iff.trans (not_congr (isUnit_matrix_map_divisionRing _ _))
  have hZero : twoGroupCostedPencil C (fun _ => 0) =
      MNSeries.C.mapMatrix (evalDivisionPencil TwoGroupField.const C TwoGroupField.letter) := by
    refine Matrix.ext fun i j => ?_
    simp only [twoGroupCostedPencil, costedPencil, evalDivisionPencil, piPow_zero, one_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply, map_add, map_sum, map_mul]
  have hZeroUnit : IsUnit (twoGroupCostedPencil C (fun _ => 0)) ↔
      IsUnit (evalDivisionPencil TwoGroupField.const C TwoGroupField.letter) := by
    rw [hZero]
    let D := TwoGroupField k (Fin g) (Fin r)
    exact isUnit_matrix_map_divisionRing (MNSeries.C : D →+* Laur D)
      (evalDivisionPencil (TwoGroupField.const : k →+* D) C TwoGroupField.letter)
  exact (hUnit cost).trans ((hUnit (fun _ => 0)).symm.trans hZeroUnit)

end

end Counting.OrderPrice
