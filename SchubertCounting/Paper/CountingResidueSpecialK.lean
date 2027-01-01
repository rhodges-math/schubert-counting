module

public import Mathlib.Algebra.Polynomial.Lifts
public import SchubertCounting.Paper.CountingResidueHenselian

/-! # The residue field of an algebraically closed valued field -/

@[expose] public section

namespace Counting

open IsLocalRing Polynomial

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The residue field of any valuation of an algebraically closed field is algebraically
closed. Lift a monic polynomial before reducing a factorization into linear terms. -/
theorem valuation_residue_isAlgClosed (v : Valuation K Γ₀) :
    IsAlgClosed (ResidueField v.valuationSubring) := by
  let O := v.valuationSubring
  apply IsAlgClosed.of_exists_root
  intro p hp hir
  have hLift := mem_lifts_of_surjective (f := residue O) residue_surjective p
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hLift hp
  have hSplit := (valuation_monic_splits v q hqm).map (residue O)
  rw [hq] at hSplit
  exact hSplit.exists_eval_eq_zero (degree_pos_of_irreducible hir).ne'

end Counting
