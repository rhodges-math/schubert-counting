module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SchubertCounting.Paper.CountingResidueRational
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Star.Pi
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.RingTheory.SimpleRing.Matrix

/-! # Residue fields of the algebraic extensions of the target field -/

@[expose] public section

namespace Counting

open IsLocalRing Polynomial
open scoped Polynomial

variable {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ₀]

private theorem eval_lt_one (v : Valuation K Γ₀) (P : K[X])
    (hP : ∀ i, v (P.coeff i) < 1) {x : K} (hx : v x ≤ 1) : v (P.eval x) < 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [v.map_mul, v.map_pow]
  calc
    v (P.coeff i) * v x ^ i ≤ v (P.coeff i) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hx) zero_le
    _ < 1 := by simpa using hP i

variable [IsAlgClosed k]

/-- An algebraic extension preserves the coefficient residue field when the coefficients
form an algebraically closed field. -/
theorem algebraic_residue_constant (v : Valuation K Γ₀) (F : IntermediateField k K)
    [Algebra.IsAlgebraic F K]
    (hConst : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hF : ∀ y ∈ F, v y ≤ 1 → ∃ c : k, v (y - algebraMap k K c) < 1)
    {x : K} (hx : v x ≤ 1) :
    ∃ c : k, v (x - algebraMap k K c) < 1 := by
  classical
  obtain ⟨P, hPn, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  let W := fun i => v (algebraMap F K (P.coeff i))
  have hSupport : P.support.Nonempty := support_nonempty.mpr hPn
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hSupport W
  have hjNZ : P.coeff j ≠ 0 := mem_support_iff.mp hj
  have hjPos : 0 < W j := v.pos_iff.mpr (by
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr hjNZ)
  let Q := C (P.coeff j)⁻¹ * P
  have hQj : Q.coeff j = 1 := by
    change (C (P.coeff j)⁻¹ * P).coeff j = 1
    rw [coeff_C_mul, inv_mul_cancel₀ hjNZ]
  have hQx : aeval x Q = 0 := by
    rw [show Q = C (P.coeff j)⁻¹ * P from rfl, map_mul, hPx, mul_zero]
  have hQI (i : ℕ) : v (algebraMap F K (Q.coeff i)) ≤ 1 := by
    have hFrac : algebraMap F K (Q.coeff i) =
        algebraMap F K (P.coeff i) / algebraMap F K (P.coeff j) := by
      rw [show Q = C (P.coeff j)⁻¹ * P from rfl, coeff_C_mul,
        mul_comm, ← div_eq_mul_inv, map_div₀]
    rw [hFrac, v.map_div, div_le_one₀ hjPos]
    by_cases hi : i ∈ P.support
    · exact (Finset.le_sup' W hi).trans_eq hmax
    · simp [show P.coeff i = 0 from not_ne_iff.mp (fun h => hi (mem_support_iff.mpr h))]
  have hCoeff (i : ℕ) : ∃ c : k, v (algebraMap F K (Q.coeff i) - algebraMap k K c) < 1 :=
    hF _ (Q.coeff i).property (hQI i)
  choose c hc using hCoeff
  let S : k[X] := ∑ i ∈ Q.support, monomial i (c i)
  have hScoeff (i : ℕ) : S.coeff i = if i ∈ Q.support then c i else 0 := by
    simp [S, Finsupp.single_apply]
  have hj' : j ∈ Q.support := mem_support_iff.mpr (by rw [hQj]; exact one_ne_zero)
  have hSn : S ≠ 0 := by
    intro h
    have hcz : c j = 0 := by simpa [hj', h] using (hScoeff j).symm
    have hlt := hc j
    simp [hQj, hcz] at hlt
  have hDiff (i : ℕ) : v (((S.map (algebraMap k K)) - (Q.map (algebraMap F K))).coeff i) < 1 := by
    rw [coeff_sub, coeff_map, coeff_map, hScoeff]
    split_ifs with hi
    · rw [← neg_sub, v.map_neg]
      exact hc i
    · simp [show Q.coeff i = 0 from not_ne_iff.mp (fun h => hi (mem_support_iff.mpr h))]
  have hSx : v (aeval x S) < 1 := by
    have h := eval_lt_one v _ hDiff hx
    simpa only [eval_sub, eval_map_algebraMap, hQx, sub_zero] using h
  have hSFact : aeval x S = algebraMap k K S.leadingCoeff *
      (S.roots.map fun c => x - algebraMap k K c).prod := by
    conv_lhs => rw [(IsAlgClosed.splits S).eq_prod_roots]
    simp [Polynomial.eval₂_multiset_prod, Polynomial.aeval_def]
  by_contra hNo
  have hNo' (c : k) : 1 ≤ v (x - algebraMap k K c) :=
    le_of_not_gt fun h => hNo ⟨c, h⟩
  have hProd (s : Multiset k) : 1 ≤ v ((s.map fun c => x - algebraMap k K c).prod) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, v.map_mul]
      simpa only [one_mul] using mul_le_mul' (hNo' a) ih
  rw [hSFact, v.map_mul, hConst _ (leadingCoeff_ne_zero.mpr hSn), one_mul] at hSx
  exact (not_lt_of_ge (hProd S.roots)) hSx

omit [IsAlgClosed k] in
/-- When every integral element is congruent to a constant, reduction identifies the residue
field with the constant field. -/
noncomputable def residueFieldEquivOfConstants (v : Valuation K Γ₀)
    (hConst : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hAll : ∀ y, v y ≤ 1 → ∃ c : k, v (y - algebraMap k K c) < 1) :
    k ≃+* ResidueField v.valuationSubring := by
  let C : k →+* v.valuationSubring :=
    (algebraMap k K).codRestrict v.valuationSubring.toSubring fun c => by
      change v (algebraMap k K c) ≤ 1
      by_cases hc : c = 0
      · simp [hc]
      · rw [hConst c hc]
  let f := (residue v.valuationSubring).comp C
  refine RingEquiv.ofBijective f ⟨f.injective, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨c, hc⟩ := hAll x x.property
  refine ⟨c, ?_⟩
  change residue v.valuationSubring (C c) = residue v.valuationSubring x
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  change v (algebraMap k K c - (x : K)) < 1
  rwa [← neg_sub, v.map_neg]

variable {Γ σ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Module ℚ Γ] [Fintype σ]

/-- Every intermediate field of the algebraic extension of the independently valued target
field has the coefficient field as its residue field. -/
noncomputable def independentlyValuedIntermediateResidue (ν : AddValuation K (WithTop Γ))
    (r : σ → K) [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) K]
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (F : IntermediateField k K) :
    k ≃+* ResidueField (ν.toValuation.comap (algebraMap F K)).valuationSubring := by
  let v := ν.toValuation
  refine residueFieldEquivOfConstants (v.comap (algebraMap F K)) (fun c hc => ?_) (fun y hy => ?_)
  · change v (algebraMap F K (algebraMap k F c)) = 1
    rw [← IsScalarTower.algebraMap_apply]
    exact hConst c hc
  · obtain ⟨c, hc⟩ := algebraic_residue_constant v (IntermediateField.adjoin k (Set.range r))
      hConst (fun z hz h => adjoin_residue_constant ν r hr hConst hW hz h) (x := (y : K)) hy
    refine ⟨c, ?_⟩
    change v (algebraMap F K (y - algebraMap k F c)) < 1
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    exact hc

end Counting
