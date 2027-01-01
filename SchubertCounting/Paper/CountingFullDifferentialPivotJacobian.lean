module

public import SchubertCounting.Paper.CountingFullDifferentialLogJacobian
public import SchubertCounting.Paper.CountingFullDifferentialIntegral

/-! # Integral triangular logarithmic change to a sequence of corner pivots -/

@[expose] public section

namespace Counting.FullDifferential

open Matrix

variable {k K Γ V : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V] {n : ℕ}

/-- The ratio of equally valued nonzero elements sits in the valuation ring as a unit. -/
theorem ratio_isUnit_of_value_eq (ν : AddValuation K (WithTop Γ)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hval : ν x = ν y) :
    ∃ a : ν.toValuation.valuationSubring, (a : K) = x / y ∧ IsUnit a := by
  let v := ν.toValuation
  have hv : v x = v y := hval
  have h₁ : v (x / y) = 1 := by
    rw [Valuation.map_div, hv, div_self (v.ne_zero_iff.mpr hy)]
  have h₂ : v (y / x) = 1 := by
    rw [Valuation.map_div, ← hv, div_self (v.ne_zero_iff.mpr hx)]
  let a : v.valuationSubring := ⟨x / y, h₁.le⟩
  let b : v.valuationSubring := ⟨y / x, h₂.le⟩
  refine ⟨a, rfl, isUnit_iff_exists_inv.mpr ⟨b, ?_⟩⟩
  apply Subtype.ext
  change x / y * (y / x) = 1
  field_simp

/-- A change from independently valued coordinates to equally valued pivots that only
uses earlier coordinates in each correction is an integral lower triangular log change
with unit diagonal, over every characteristic. -/
theorem exists_integral_pivot_log_change (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (g p c : Fin n → K) (hg : ∀ i, g i ≠ 0) (hp : ∀ i, p i ≠ 0)
    (hi : LinearIndependent ℚ (fun i => ψ (val0 ν (g i))))
    (hval : ∀ i, ν (g i) = ν (p i)) (hpc : ∀ i, p i = g i + c i)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin k
      (Set.range fun j : {j : Fin n // j < i} => g j.val))
    (D E : Fin n → Derivation k K K)
    (hD : ∀ i j, D j (g i) = if i = j then g i else 0) :
    ∃ (L : Matrix (Fin n) (Fin n) ν.toValuation.valuationSubring)
      (a : Fin n → ν.toValuation.valuationSubring),
      L.IsLowerTriangular ∧ (∀ i, L i i = a i) ∧ (∀ i, IsUnit (a i)) ∧
      (∀ i, (a i : K) = g i / p i) ∧
      logJacobian E p = L.map ν.toValuation.valuationSubring.subtype * logJacobian E g := by
  let v := ν.toValuation
  have hpF (i) : p i ∈ IntermediateField.adjoin k (Set.range g) := by
    rw [hpc]
    exact add_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
      (IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact Set.mem_range_self j.val)
        (hc i))
  have hBound (j i) : ν (g i) ≤ ν (D j (g i)) := by
    rw [hD]
    split_ifs with he
    · exact le_rfl
    · rw [ν.map_zero]
      exact le_top
  have hIntegral (i j) : logJacobian D p i j ∈ v.valuationSubring :=
    logDerivative_integral_adjoin ν ψ (D j) hConst hg hi (hBound j) (hpF i)
  let L : Matrix (Fin n) (Fin n) v.valuationSubring :=
    fun i j => ⟨logJacobian D p i j, hIntegral i j⟩
  have hcD (i j) (hij : i ≤ j) : D j (c i) = 0 := by
    have h := derivation_eq_at_adjoin (D := D j) (E := 0)
        (x := fun l : {l : Fin n // l < i} => g l.val)
      (fun l => by rw [hD, ite_eq_right (ne_of_lt (lt_of_lt_of_le l.property hij))]; rfl) (hc i)
    exact h
  have hDiag (i) : (L i i : K) = g i / p i := by
    change (p i)⁻¹ * D i (p i) = g i / p i
    rw [show D i (p i) = g i from by
      rw [hpc, map_add, hcD i i le_rfl, add_zero, hD, ite_eq_left rfl], div_eq_inv_mul]
  have hLow : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    apply Subtype.ext
    change (p i)⁻¹ * D j (p i) = 0
    rw [show D j (p i) = 0 from by
      rw [hpc, map_add, hcD i j hij'.le, add_zero, hD, ite_eq_right hij'.ne], mul_zero]
  have hUnit (i) : IsUnit (L i i) := by
    obtain ⟨a, ha, hu⟩ := ratio_isUnit_of_value_eq ν (hg i) (hp i) (hval i)
    have hEq : L i i = a := Subtype.ext ((hDiag i).trans ha.symm)
    simpa only [hEq] using hu
  exact ⟨L, fun i => L i i, hLow, fun _ => rfl, hUnit, hDiag,
    logJacobian_chain hg D hD E p hpF⟩

end Counting.FullDifferential
