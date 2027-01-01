module

public import SchubertCounting.Paper.CountingTensorGaussQuotient

/-! # Finite central supports with tie-breaking exponents

An injective assignment to the refined exponent group gives each coefficient
a separate position. For any cost refinement the least nonzero matrix term
has its original coefficient matrix, so fullness of the finitely many
coefficients certifies the determinant and entry values.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative

noncomputable section

variable {Γ K n T : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K]

local notation "L" => MNSeries (Multiplicative Γ) K

/-- Form a matrix of central series from a finite list of matrix coefficients. -/
def finiteMatrixSeries (s : Finset T) (w : T → Γ) (A : T → Matrix n n K) : Matrix n n L :=
  fun i j => ∑ d ∈ s, MNSeries.single (ofAdd (w d)) (A d i j)

/-- The coefficient of a finite matrix series at `p` sums the matrices of weight `p`. -/
theorem finiteMatrixSeries_coeff (s : Finset T) (w : T → Γ) (A : T → Matrix n n K)
    (i j : n) (p : Γ) :
    (finiteMatrixSeries s w A i j).coeff (ofAdd p) =
      ∑ d ∈ s, if p = w d then A d i j else 0 := by
  change MNSeries.coeffHom (ofAdd p) (∑ d ∈ s, MNSeries.single (ofAdd (w d)) (A d i j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ =>
    MNSeries.coeff_single (ofAdd (w d)) (A d i j) (ofAdd p)

/-- The value of each entry is bounded below by the least exponent of the finite support. -/
theorem finiteMatrixSeries_lower (s : Finset T) (w : T → Γ) (A : T → Matrix n n K)
    {p : Γ} (hp : ∀ d ∈ s, p ≤ w d) (i j : n) :
    (p : WithTop Γ) ≤ leadingVal (finiteMatrixSeries s w A i j) := by
  let M := finiteMatrixSeries s w A
  by_cases hz : M i j = 0
  · change (p : WithTop Γ) ≤ leadingVal (M i j)
    rw [hz, leadingVal.map_zero]
    exact le_top
  · change (p : WithTop Γ) ≤ leadingVal (M i j)
    rw [leadingVal_apply_of_ne hz, WithTop.coe_le_coe]
    by_contra hlt
    have H := order_mem_support hz
    change (finiteMatrixSeries s w A i j).coeff (ofAdd ((M i j).order.toAdd)) ≠ 0 at H
    rw [finiteMatrixSeries_coeff] at H
    apply H
    refine Finset.sum_eq_zero fun d hd => ?_
    split
    · rename_i he
      exact (hlt (by rw [he]; exact hp d hd)).elim
    · rfl

/-- Distinct exponents retain each coefficient independently. -/
theorem finiteMatrixSeries_coeff_selected (s : Finset T) (w : T → Γ) (A : T → Matrix n n K)
    (hw : Set.InjOn w s) {d : T} (hd : d ∈ s) :
    (finiteMatrixSeries s w A).map (fun f : L => f.coeff (ofAdd (w d))) = A d := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, finiteMatrixSeries_coeff]
  rw [Finset.sum_eq_single d]
  · rw [ite_eq_left rfl]
  · intro e he hne
    exact ite_eq_right (fun h => hne (hw he hd h.symm))
  · exact fun he => (he hd).elim

variable [Fintype n] [DecidableEq n]

end

end Counting.GaussSeries
