module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import SchubertCounting.Paper.CountingResidueMonomial
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.Subfield

/-! # Residues of the rational field at independent values -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {k K σ Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ₀]

private theorem dominant_calc (v : Valuation K Γ₀) (r : σ → K)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support)
    (hv : ∀ m ∈ P.support, m ≠ a → v (residueScaledCoeff r P m) < v (residueScaledCoeff r P a))
    (hP : aeval r P ≠ 0) :
    v (aeval r P) = v (residueScaledCoeff r P a) ∧
      v (aeval r P - residueScaledCoeff r P a) < v (aeval r P) := by
  classical
  let f := residueScaledCoeff r P
  have hy : aeval r P = ∑ i ∈ P.support, f i := by
    simpa only [f, residueScaledCoeff, map_sum] using congrArg (aeval r) P.as_sum
  have hTail : aeval r P - f a = ∑ i ∈ P.support.erase a, f i := by
    nth_rw 1 [hy]
    rw [← Finset.sum_erase_add P.support f ha, add_sub_cancel_right]
  have hVal : v (aeval r P) = v (f a) := by
    rw [hy]
    exact v.map_sum_eq_of_lt ha fun i hi =>
      hv i (Finset.mem_sdiff.mp hi).1 (fun h => (Finset.mem_sdiff.mp hi).2 (by simp [h]))
  refine ⟨hVal, ?_⟩
  rw [hTail]
  exact v.map_sum_lt (v.ne_zero_iff.mpr hP) fun m hm =>
    (hv m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)).trans_eq hVal.symm

/-- Every integral element of the field generated at distinct monomial values is congruent
to a constant from the coefficient field. -/
theorem adjoin_residue_constant_of_distinct (v : Valuation K Γ₀) (r : σ → K)
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hDistinct : Function.Injective fun m : σ →₀ ℕ => v (m.prod fun i n => r i ^ n))
    {y : K} (hyF : y ∈ IntermediateField.adjoin k (Set.range r)) (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k K c) < 1 := by
  classical
  by_cases hpos : v y < 1
  · exact ⟨0, by simpa using hpos⟩
  have hyOne : v y = 1 := le_antisymm hy (le_of_not_gt hpos)
  have hyN : y ≠ 0 := fun h => by simp [h] at hyOne
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff k r y).mp hyF
  have hp : aeval r P ≠ 0 := fun h => hyN (by simp [hPQ, h])
  have hq : aeval r Q ≠ 0 := fun h => hyN (by simp [hPQ, h])
  have hP : P ≠ 0 := fun h => hp (by simp [h])
  have hQ : Q ≠ 0 := fun h => hq (by simp [h])
  obtain ⟨p, hpMem, hpLt, -, -⟩ := exists_monomial_reduction v r P hP hr hConst hDistinct
  obtain ⟨q, hqMem, hqLt, -, -⟩ := exists_monomial_reduction v r Q hQ hr hConst hDistinct
  obtain ⟨hpVal, hpTail⟩ := dominant_calc v r hpMem hpLt hp
  obtain ⟨hqVal, hqTail⟩ := dominant_calc v r hqMem hqLt hq
  have hRat : v (aeval r P) = v (aeval r Q) := by
    rwa [hPQ, v.map_div, div_eq_one_iff_eq (v.ne_zero_iff.mpr hq)] at hyOne
  have hterm (R : MvPolynomial σ k) {m : σ →₀ ℕ} (hm : m ∈ R.support) :
      v (residueScaledCoeff r R m) = v (m.prod fun i n => r i ^ n) := by
    rw [residueScaledCoeff, aeval_monomial, v.map_mul, hConst _ (mem_support_iff.mp hm), one_mul]
  have hpq : p = q := hDistinct
    ((hterm P hpMem).symm.trans (hpVal.symm.trans (hRat.trans (hqVal.trans (hterm Q hqMem)))))
  subst q
  let c := P.coeff p / Q.coeff p
  have hqc : Q.coeff p ≠ 0 := mem_support_iff.mp hqMem
  have hc : c ≠ 0 := div_ne_zero (mem_support_iff.mp hpMem) hqc
  have hmatch : residueScaledCoeff r P p = algebraMap k K c * residueScaledCoeff r Q p := by
    simp only [residueScaledCoeff, aeval_monomial, ← mul_assoc, ← map_mul]
    rw [show c * Q.coeff p = P.coeff p from div_mul_cancel₀ _ hqc]
  refine ⟨c, ?_⟩
  have hnum : aeval r P - algebraMap k K c * aeval r Q =
      (aeval r P - residueScaledCoeff r P p) -
      algebraMap k K c * (aeval r Q - residueScaledCoeff r Q p) := by
    rw [hmatch]
    ring
  have hmul : v (algebraMap k K c * (aeval r Q - residueScaledCoeff r Q p)) < v (aeval r Q) := by
    rwa [v.map_mul, hConst _ hc, one_mul]
  rw [hPQ, ← show (aeval r P - algebraMap k K c * aeval r Q) / aeval r Q =
    aeval r P / aeval r Q - algebraMap k K c by rw [sub_div, mul_div_cancel_right₀ _ hq],
    v.map_div, div_lt_one₀ (v.pos_iff.mpr hq), hnum]
  exact v.map_sub_lt (hpTail.trans_eq hRat) hmul

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Module ℚ Γ] [Fintype σ]

/-- The residue of a rational expression in independently valued generators is a coefficient
field constant. -/
theorem adjoin_residue_constant (ν : AddValuation K (WithTop Γ)) (r : σ → K)
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    {y : K} (hyF : y ∈ IntermediateField.adjoin k (Set.range r)) (hy : 0 ≤ ν y) :
    ∃ c : k, 0 < ν (y - algebraMap k K c) :=
  adjoin_residue_constant_of_distinct ν.toValuation r hr hConst
    (valuedMonomials_injective ν r hr hW) hyF hy

end Counting
