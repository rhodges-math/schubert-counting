module

public import SchubertCounting.Paper.CountingFoldedTowerDegrees
public import SchubertCounting.Paper.CountingFoldedSquareData

/-! # Applying the folded proof to the generators chosen by the table algorithm -/

@[expose] public section

namespace Counting.FoldedTupleShape

open Module

noncomputable section

variable (R : FoldedTupleShape) {z : List Bool}

/-- The positive cycle side length is represented by one more than its predecessor. -/
theorem cycle_pred_succ (z : List Bool) : R.cycle z - 1 + 1 = R.cycle z :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

variable {K P L Q M : Type*} [Field K] [Field P] [Field L] [Field Q] [Field M]
  [Fintype K] [Fintype P] [Finite L] [Fintype Q] [Finite M]
  [Algebra K P] [Algebra P L] [Algebra K L] [Algebra K Q] [Algebra Q M]
  [Algebra K M] [Algebra L M] [IsScalarTower K P L] [IsScalarTower K Q M]

/-- Matching the degrees and the last-step generators supplies the exact square construction. -/
def squareOfTower (hs : 0 < R.sizeBound z) (γ : K) (hγ : R.stretchLimit z < orderOf γ)
    (α : L) (hα : α ∉ Set.range (algebraMap P L)) (β : M)
    (hβ : β ∉ Set.range (algebraMap Q M))
    (hP : finrank K P = R.preConjugateDegree z) (hL : finrank P L = 2)
    (hQ : finrank K Q = 2 ^ (R.preConjugateExponent z + 1 + R.preWrapExponent z))
    (hM : finrank Q M = 2) :
    FoldedSquareData (K := K) (L := L) (M := M) (R.sizeBound z) (R.letters z) where
  b := R.inputs z
  m := R.cycle z - 1
  q := R.orbit z
  γ := γ
  α := α
  β := β
  σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  τ := FiniteField.frobeniusAlgEquivOfAlgebraic K M
  gap := (R.cycle_pred_succ z).trans (foldedCycle_gap hs)
  large := (R.cycle_pred_succ z).symm ▸ foldedCycle_large _ _
  order_bound := by rw [R.cycle_pred_succ z]; exact hγ.le
  distinct_α := by
    rw [R.cycle_pred_succ z]
    have he := foldedQuadratic_orbit (R.preConjugateExponent z) hP hL α hα
    rwa [R.preConjugateExponent_succ hs] at he
  σ_pow := by
    rw [R.cycle_pred_succ z]
    have hDim : finrank K L = R.cycle z := by
      rw [← Module.finrank_mul_finrank K P L, hP, hL, ← pow_succ]
      rw [R.preConjugateExponent_succ hs]
      rfl
    rw [← hDim, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L]
    exact pow_orderOf_eq_one _
  τ_extends x := by
    change (algebraMap L M x) ^ Fintype.card K = algebraMap L M (x ^ Fintype.card K)
    rw [map_pow]
  β_ne := by intro hz; exact hβ ⟨0, by rw [map_zero, hz]⟩
  distinct_β := by
    have he := foldedQuadratic_orbit
      (R.preConjugateExponent z + 1 + R.preWrapExponent z) hQ hM β hβ
    rwa [R.preWrapExponent_add hs] at he
  orbit_bound := (R.cycle_pred_succ z).symm ▸ foldedOrbit_large _ _

end
end Counting.FoldedTupleShape
