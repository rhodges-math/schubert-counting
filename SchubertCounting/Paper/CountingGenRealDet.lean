module

public import SchubertCounting.Paper.CountingCyclicTextSplitValue

/-! # The determinant bound (5.30)

* `card_nsmul_le_valuation_det`: each product in the expansion of `det M` has `card c` entries,
  so `ν(det M) ≥ card c · min_{ij} ν(M_ij)`.
* `generic_det_bound`: **(5.30)**, `ν(det(A_ij)) ≥ h min ν(A_ij) ≥ h ν(A)` for `A ∈ 𝒟(z)`.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix CyclicText CentralMultivar

/-- Every product in the expansion of `det M` has `card c` entries, so
`ν(det M) ≥ card c · min_{ij} ν(M_ij)`. -/
theorem card_nsmul_le_valuation_det {R c : Type*} [CommRing R] [Fintype c] [DecidableEq c]
    (ν : AddValuation R (WithTop ℝ)) (M : Matrix c c R) :
    Fintype.card c • (Finset.univ.inf fun ij : c × c => ν (M ij.1 ij.2)) ≤ ν M.det := by
  set μ := Finset.univ.inf fun ij : c × c => ν (M ij.1 ij.2)
  have hprod (s : Finset c) (f : c → R) : ν (∏ i ∈ s, f i) = ∑ i ∈ s, ν (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ν.map_mul, ih]
  rw [Matrix.det_apply']
  refine ν.map_le_sum fun σ _ => ?_
  have hs : ν ((Equiv.Perm.sign σ : ℤ) : R) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [ν.map_mul, hs, zero_add, hprod]
  calc Fintype.card c • μ = ∑ _i : c, μ := by rw [Finset.sum_const, Finset.card_univ]
    _ ≤ ∑ i, ν (M (σ i) i) := Finset.sum_le_sum fun i _ =>
        Finset.inf_le (f := fun ij : c × c => ν (M ij.1 ij.2)) (Finset.mem_univ (σ i, i))

variable (k : Type) [Field k] (m : ℕ) (T : Type)
variable {ι : Type} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

/-- **(5.30)** For `A ∈ 𝒟(z)` with split image `(A_ij)`,
`ν(det(A_ij)) ≥ h min_{ij} ν(A_ij) ≥ h ν(A)`. -/
theorem generic_det_bound (w : (ι →₀ ℕ) →+ ℝ) (x : Frac (cycText k m T) ι) :
    let ν := Counting.weightedGaussFrac zeroConstantValuation w
    let M := splitCentralFraction (textSplit k m T) x
    (m + 1) • (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) ≤
        ν M.det ∧
      (m + 1) • fractionGaussValue w x ≤
        (m + 1) • (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) := by
  intro ν M
  have hmin := (generic_text k m T w x).1
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_fin] using card_nsmul_le_valuation_det ν M
  · rw [show (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) =
      fractionGaussValue w x from hmin]

end Counting.GaussSeries
