module

public import SchubertCounting.Paper.CountingRankForestConsistency

/-! # The integral square determined by the normalized path orders -/

@[expose] public section

namespace Counting.RankExample.ForestReduction

open Matrix

variable {r : ℕ} {K Γ : Type} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- In a normalized path square, the parent coefficient has value zero and
all other off-diagonal coefficients have positive value. This gives exactly
the traversal matrix after reduction to the residue field. -/
theorem integral_traversal_of_values (ν : AddValuation K (WithTop Γ))
    (X : Matrix (Fin r) (Fin r) K) (parent root : Fin r → Fin r)
    (hBefore : ∀ i, parent i ≠ i → parent i < i)
    (hRoot : ∀ i, root (parent i) = root i) (hFixed : ∀ i, parent i = i → root i = i)
    (hDiag : ∀ i, X i i = 1)
    (hParent : ∀ i, parent i ≠ i → ν (X i (parent i)) = 0)
    (hRest : ∀ i j, j ≠ i → j ≠ parent i → 0 < ν (X i j)) :
    ∃ (A : Matrix (Fin r) (Fin r) ν.toValuation.valuationSubring)
      (F : Traversal r (IsLocalRing.ResidueField ν.toValuation.valuationSubring)),
      (∀ i j, (A i j : K) = X i j) ∧ F.parent = parent ∧ F.root = root ∧
        A.map (IsLocalRing.residue ν.toValuation.valuationSubring) = F.matrix := by
  let R := ν.toValuation.valuationSubring
  have hInt (i j : Fin r) : ν (X i j) ≥ 0 := by
    by_cases h : j = i
    · subst j
      rw [hDiag, ν.map_one]
    · by_cases hp : j = parent i
      · subst j
        rw [hParent i h]
      · exact (hRest i j h hp).le
  let A : Matrix (Fin r) (Fin r) R := fun i j => ⟨X i j, hInt i j⟩
  let res := IsLocalRing.residue R
  have hUnit (i j : Fin r) : IsUnit (A i j) ↔ ν (X i j) = 0 :=
    (Valuation.valuationSubring.integers ν.toValuation).isUnit_iff_valuation_eq_one
  have hNonzero (i j : Fin r) : res (A i j) ≠ 0 ↔ ν (X i j) = 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (A i j)).trans (hUnit i j)
  let F : Traversal r (IsLocalRing.ResidueField R) :=
    ⟨parent, root, fun i => -res (A i (parent i)), hBefore, hRoot, hFixed,
      fun i hi => neg_ne_zero.mpr ((hNonzero i (parent i)).2 (hParent i hi))⟩
  refine ⟨A, F, fun _ _ => rfl, rfl, rfl, Matrix.ext fun i j => ?_⟩
  change res (A i j) = (if j = i then 1 else 0) -
    if parent i ≠ i ∧ j = parent i then -res (A i (parent i)) else 0
  by_cases hij : j = i
  · subst j
    have hn : ¬ (parent i ≠ i ∧ i = parent i) := fun h => h.1 h.2.symm
    have hAi : A i i = 1 := Subtype.ext (hDiag i)
    simp [hn, hAi]
  · by_cases hp : j = parent i
    · subst j
      simp [hij]
    · have hv := (hRest i j hij hp).ne'
      have hz : res (A i j) = 0 := not_ne_iff.mp (fun h => hv ((hNonzero i j).1 h))
      simp [hij, hp, hz]

end Counting.RankExample.ForestReduction
